//! Büyük asallarda aday bulmaya yönelik, sabit tohumlu yerel arama.
//! Başarısız bir koşu, herhangi bir boyutu elemek için kullanılamaz.
use std::env;

struct Random(u64);

impl Random {
    fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut v = self.0;
        v = (v ^ (v >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        v = (v ^ (v >> 27)).wrapping_mul(0x94d049bb133111eb);
        v ^ (v >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        ((self.word() as u128 * n as u128) >> 64) as usize
    }
    fn shuffle(&mut self, a: &mut [usize]) {
        for i in (1..a.len()).rev() {
            a.swap(i, self.below(i + 1));
        }
    }
}

struct Trial {
    p: usize,
    n: usize,
    x: usize,
    y: usize,
    left: Vec<usize>,
    right: Vec<usize>,
    mass: Vec<usize>,
    histogram: Vec<usize>,
}

impl Trial {
    fn new(rng: &mut Random, p: usize, n: usize, x: usize, shape: usize) -> Self {
        let y = p + 4 - n - x;
        let mut left: Vec<usize> = (0..p).collect();
        let mut right = left.clone();
        // Rastgele kümelere ek olarak birkaç ayrı aralık ve yaklaşık altgrup
        // biçiminde başlangıçlar da deneriz.
        if shape % 3 == 0 {
            rng.shuffle(&mut left);
            rng.shuffle(&mut right);
        } else {
            let parts = 2 + rng.below(x.min(8) - 1);
            let step = 1 + rng.below(p - 1);
            for a in [&mut left, &mut right] {
                let size = if shape % 3 == 1 {
                    parts
                } else {
                    1 + rng.below(parts)
                };
                a.sort_by_key(|&z| ((z * size) % p, z));
                for z in a.iter_mut() {
                    *z = *z * step % p;
                }
            }
            let noise = 1 + rng.below(n / 3);
            for _ in 0..noise {
                left.swap(rng.below(x), x + rng.below(p - x));
                right.swap(rng.below(y), y + rng.below(p - y));
            }
        }
        let mut mass = vec![0; p];
        for &a in &left[..x] {
            for &t in &right[..y] {
                mass[(t + p - a) % p] += 1;
            }
        }
        let mut histogram = vec![0; x + 2];
        for &k in &mass {
            histogram[k] += 1;
        }
        Self {
            p,
            n,
            x,
            y,
            left,
            right,
            mass,
            histogram,
        }
    }

    // Tek bir eşleşmenin farkına ait sayacı ve sayacın frekansını değiştirir.
    #[inline(always)]
    fn replace(&mut self, old: usize, new: usize) {
        let u = if old >= self.p { old - self.p } else { old };
        let v = if new >= self.p { new - self.p } else { new };
        let s = self.mass[u];
        let t = self.mass[v];
        self.histogram[s] -= 1;
        self.histogram[t] -= 1;
        self.mass[u] -= 1;
        self.mass[v] += 1;
        self.histogram[s - 1] += 1;
        self.histogram[t + 1] += 1;
    }

    fn swap(&mut self, side: bool, i: usize, j: usize) {
        if side {
            for k in 0..self.y {
                self.replace(
                    self.right[k] + self.p - self.left[i],
                    self.right[k] + self.p - self.left[j],
                );
            }
            self.left.swap(i, j);
        } else {
            for k in 0..self.x {
                self.replace(
                    self.right[i] + self.p - self.left[k],
                    self.right[j] + self.p - self.left[k],
                );
            }
            self.right.swap(i, j);
        }
    }

    // Koşulu en az ihlal eden n satırı her turda yeniden seçeriz.
    fn score(&self, penalty: usize) -> usize {
        let mut left = self.n.saturating_sub(self.histogram[0] + self.histogram[1]);
        let mut score = left * penalty;
        for k in 2..self.histogram.len() {
            if left == 0 {
                break;
            }
            let count = left.min(self.histogram[k]);
            score += count * (k - 1);
            left -= count;
        }
        score
    }

    // Çıktıdan önce yasak fonksiyonunu ve toplamları sayaçlardan bağımsız kurarız.
    fn witness(&self) {
        let mut a = self.left[..self.x].to_vec();
        let mut t = self.right[..self.y].to_vec();
        a.sort();
        t.sort();
        let mut rows = Vec::new();
        let mut forbidden = Vec::new();
        let mut sums = vec![false; self.p];
        for b in 0..self.p {
            let candidates: Vec<_> = a
                .iter()
                .copied()
                .filter(|&v| t.contains(&((v + b) % self.p)))
                .collect();
            if candidates.len() > 1 {
                continue;
            }
            let col = candidates.first().copied().unwrap_or(a[0]);
            for &v in &a {
                if v != col {
                    sums[(b + v) % self.p] = true;
                }
            }
            rows.push(b);
            forbidden.push(col);
            if rows.len() == self.n {
                break;
            }
        }
        let accepted: Vec<_> = (0..self.p).filter(|&i| sums[i]).collect();
        assert_eq!(rows.len(), self.n);
        assert!(self.x >= self.n && self.x + 2 * self.n <= self.p);
        assert!(accepted.len() + 3 < self.x + self.n);
        println!("{{\"status\":\"WITNESS\",\"p\":{},\"A\":{a:?},\"B\":{rows:?},\"f\":{forbidden:?},\"T\":{t:?},\"S\":{accepted:?}}}",self.p);
    }
}

fn run(rng: &mut Random, mut t: Trial, steps: usize, penalty: usize) -> Option<usize> {
    let mut score = t.score(penalty);
    let mut best = score;
    let mut temp = ((t.n as f64).sqrt() * 0.8 + penalty as f64 * 0.45).max(1.0);
    let ratio = (0.07 / temp).powf(1.0 / steps as f64);
    for _ in 0..steps {
        if score == 0 {
            t.witness();
            return None;
        }
        let side = rng.below(2) == 0;
        let m = if side { t.x } else { t.y };
        let i = rng.below(m);
        let j = m + rng.below(t.p - m);
        t.swap(side, i, j);
        let proposal = t.score(penalty);
        if proposal <= score
            || ((rng.word() >> 11) as f64)
                < 9007199254740992.0 * (-((proposal - score) as f64) / temp).exp()
        {
            score = proposal;
            best = best.min(score);
        } else {
            t.swap(side, i, j);
        }
        temp *= ratio;
    }
    if score == 0 {
        t.witness();
        return None;
    }
    Some(best)
}

fn is_prime(p: usize) -> bool {
    p > 1 && !(2..).take_while(|i| i * i <= p).any(|i| p % i == 0)
}

fn main() {
    let params: Vec<usize> = env::args().skip(1).map(|s| s.parse().unwrap()).collect();
    assert!(
        params.len() == 5
            && params[0] >= 29
            && params[1] >= params[0]
            && params[1] <= 1_000_000
            && params[2] > 0
            && params[3] > 0,
        "Parametreler sırasıyla en küçük asal, üst sınır, tekrar, adım, tohum"
    );
    let mut rng = Random(params[4] as u64);
    for p in (params[0]..=params[1]).filter(|&p| is_prime(p)) {
        let mut nearest = 0;
        let mut min = usize::MAX;
        for i in 0..params[2] {
            let hi = p / 3;
            let n = match i % 5 {
                0 => hi,
                1 => hi.saturating_sub(1).max(8),
                2 => 8 + rng.below(hi - 7),
                _ => hi - rng.below(hi / 4 + 1).min(hi - 8),
            };
            let top = ((p + 4 - n) / 2).min(p - 2 * n).min(3 * n - 8);
            let x = match (i / 5) % 4 {
                0 | 1 => n,
                2 => top,
                _ => n + rng.below(top + 1 - n),
            };
            let penalty = [0, 1, 3, 0][i % 4];
            let trial = Trial::new(&mut rng, p, n, x, (i / 7) % 3);
            if let Some(v) = run(&mut rng, trial, params[3], penalty) {
                min = min.min(v - penalty);
                nearest += usize::from(v == 1 + penalty);
            } else {
                return;
            }
        }
        println!("{{\"status\":\"NO_HIT\",\"p\":{p},\"trials\":{},\"steps\":{},\"best_adjusted_score\":{min},\"one_excess\":{nearest}}}",params[2],params[3]);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn rollback_restores_both_histograms() {
        let mut rng = Random(13122026);
        for seed in 0..6 {
            let mut t = Trial::new(&mut rng, 59, 19, 19, seed);
            let (x, y) = (t.left.clone(), t.right.clone());
            let (mass, histogram) = (t.mass.clone(), t.histogram.clone());
            for side in [true, false] {
                let m = if side { t.x } else { t.y };
                for i in 0..m {
                    for j in m..t.p {
                        t.swap(side, i, j);
                        t.swap(side, i, j);
                        assert_eq!(mass, t.mass);
                        assert_eq!(histogram, t.histogram);
                        assert_eq!(x, t.left);
                        assert_eq!(y, t.right);
                    }
                }
            }
        }
    }

    #[test]
    fn incremental_count_matches_direct_count() {
        let mut rng = Random(13579);
        for (p, n, x) in [(29, 8, 8), (61, 13, 17), (113, 27, 32)] {
            let mut t = Trial::new(&mut rng, p, n, x, 0);
            for _ in 0..2000 {
                let side = rng.below(2) > 0;
                let m = if side { t.x } else { t.y };
                t.swap(side, rng.below(m), m + rng.below(p - m));
                let mut direct: Vec<_> = (0..p)
                    .map(|b| {
                        t.left[..x]
                            .iter()
                            .filter(|&&v| t.right[..t.y].contains(&((v + b) % p)))
                            .count()
                    })
                    .collect();
                assert_eq!(t.mass, direct);
                direct.sort();
                for penalty in [0, 4] {
                    assert_eq!(
                        t.score(penalty),
                        direct[..n]
                            .iter()
                            .filter(|&&v| v > 1)
                            .map(|&v| v - 1 + penalty)
                            .sum()
                    );
                }
            }
        }
    }
}
