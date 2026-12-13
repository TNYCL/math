//! Ouyang 1.13 için eksiksiz bit kümesi taraması. Yalnızca tek sözcüğe sığan modüller.
mod frontier;
use std::{env, time::Instant};

type Mask = u64;

fn low(count: u32) -> Mask {
    (1u64 << count) - 1
}
fn bit(index: u32) -> Mask {
    1u64 << index
}
fn first(mask: &mut Mask) -> u32 {
    let i = mask.trailing_zeros();
    *mask &= *mask - 1;
    i
}
fn positions(mut mask: Mask) -> Vec<u32> {
    let mut values = Vec::new();
    while mask != 0 {
        values.push(first(&mut mask));
    }
    values
}
fn rotate(set: Mask, shift: u32, p: u32) -> Mask {
    ((set << shift) & low(p)) | (set >> (p - shift))
}

// Her afin sınıfta küçük basamaklarda 1'i yeğleyen tek bir küme kalır.
// 0 ile 1'i içeren temsilciler arasında karşılaştırma yeterlidir.
fn canonical(x: Mask, p: u32) -> bool {
    let mut points = x;
    while points != 0 {
        let a = first(&mut points);
        let mut steps = rotate(x, p - a, p) & !1;
        while steps != 0 {
            let step = first(&mut steps);
            let mut val = a + step;
            if val >= p {
                val -= p;
            }
            for index in 2..p {
                val += step;
                if val >= p {
                    val -= p
                }
                let left = x & bit(index) != 0;
                let right = x & bit(val) != 0;
                if left != right {
                    if right {
                        return false;
                    }
                    break;
                }
            }
        }
    }
    true
}

#[derive(Default)]
struct Counts {
    classes: u64,
    pairs: u64,
    nodes: u64,
    leaves: u64,
}

struct Search {
    p: u32,
    n: u32,
    bound: u32,
    rows: [Mask; 64],
    candidates: Mask,
    counts: Counts,
}

impl Search {
    fn new(p: u32, n: u32, x: u32) -> Self {
        Self {
            p,
            n,
            bound: x + n - 4,
            rows: [0; 64],
            candidates: 0,
            counts: Counts::default(),
        }
    }

    // Sadece bir satırda geçen bir toplamı silmek hiçbir zaman dezavantajlı
    // değildir. Diğer silinebilir toplamların her biri en az iki satır kullanır.
    fn max_removable(&self, mut rows: Mask, singles: Mask) -> u32 {
        let k = rows.count_ones();
        let mut cheap = 0;
        while rows != 0 {
            if self.rows[first(&mut rows) as usize] & singles != 0 {
                cheap += 1;
            }
        }
        cheap + (k - cheap) / 2
    }

    // Seçilen herhangi iki silinecek toplam aynı satırda bulunamaz.
    fn pack(&self, mut allowed: Mask, rows: Mask, need: u32) -> Option<Mask> {
        if need == 0 {
            return Some(0);
        }
        while allowed.count_ones() >= need {
            let item = bit(first(&mut allowed));
            let mut pool = rows;
            let mut remaining = allowed;
            while pool != 0 {
                let r = self.rows[first(&mut pool) as usize];
                if r & item != 0 {
                    remaining &= !r;
                }
            }
            if let Some(answer) = self.pack(remaining, rows, need - 1) {
                return Some(answer | item);
            }
        }
        None
    }

    fn visit(
        &mut self,
        rows: Mask,
        union: Mask,
        multiple: Mask,
        mut options: Mask,
        gap: u32,
    ) -> Option<(Mask, Mask)> {
        self.counts.nodes += 1;
        let k = rows.count_ones();
        let overshoot = union.count_ones().saturating_sub(self.bound);
        if overshoot > k {
            return None;
        }
        if overshoot > k / 2 && overshoot > self.max_removable(rows, union & !multiple) {
            return None;
        }
        if k == self.n {
            self.counts.leaves += 1;
            if let Some(removed) = self.pack(union, rows, overshoot) {
                let mut other = low(self.p) & !(union & !removed);
                while other.count_ones() > self.p - self.bound {
                    first(&mut other);
                }
                return Some((rows, other));
            }
            return None;
        }
        // Sonraki her satır mevcut birlikle de uyumlu olmalıdır.
        let mut scan = options;
        while scan != 0 {
            let j = first(&mut scan);
            if (union | self.rows[j as usize]).count_ones() > self.bound + k + 1 {
                options &= !bit(j);
            }
        }
        while options.count_ones() >= self.n - k {
            let j = first(&mut options);
            if j + gap * (self.n - k) > self.p {
                break;
            }
            let new = self.rows[j as usize];
            let tail = options & rotate(self.candidates, j, self.p) & !low(j + gap);
            if let Some(result) = self.visit(
                rows | bit(j),
                union | new,
                multiple | (union & new),
                tail,
                gap,
            ) {
                return Some(result);
            }
        }
        None
    }

    fn try_set(&mut self, set: Mask) -> Option<(Mask, Mask)> {
        self.counts.classes += 1;
        self.candidates = 0;
        for i in 0..self.p {
            self.rows[i as usize] = rotate(set, i, self.p);
            if i > 0 && (set | self.rows[i as usize]).count_ones() <= self.bound + 2 {
                self.candidates |= bit(i);
            }
        }
        // B-B en az 2n-1 elemanlıdır (Cauchy–Davenport).
        if self.candidates.count_ones() < 2 * self.n - 2 {
            return None;
        }
        self.counts.pairs += 1;
        // Satır kümesini en küçük çevrimsel aralığı 0'dan başlayacak biçimde öteleriz.
        for gap in 1..=self.p / self.n {
            if self.candidates & bit(gap) == 0 {
                continue;
            }
            let new = self.rows[gap as usize];
            let tail = self.candidates
                & rotate(self.candidates, gap, self.p)
                & !low(2 * gap)
                & low(self.p - gap + 1);
            if let Some(result) = self.visit(1 | bit(gap), set | new, set & new, tail, gap) {
                return Some(result);
            }
        }
        None
    }
}

fn print_witness(p: u32, m: u32, x: Mask, rows: Mask, other: Mask) {
    // X küçük taraftır. X = -T seçilmişse, diğer taraf -A olur.
    let negative = |mask: Mask| {
        positions(mask)
            .into_iter()
            .fold(0, |r, i| r | bit((p - i) % p))
    };
    let (a, t) = if x.count_ones() == m {
        (x, other)
    } else {
        (negative(other), negative(x))
    };
    let mut forbidden = Vec::new();
    let mut sums = 0;
    for b in positions(rows) {
        let hits = a & rotate(t, p - b, p);
        assert!(hits.count_ones() <= 1);
        let chosen = if hits != 0 {
            hits.trailing_zeros()
        } else {
            a.trailing_zeros()
        };
        forbidden.push(chosen);
        sums |= rotate(a & !bit(chosen), b, p);
    }
    assert_eq!(a.count_ones(), m);
    assert!(sums.count_ones() + 3 < m + rows.count_ones());
    println!(
        "{{\"p\":{p},\"A\":{:?},\"B\":{:?},\"f\":{:?},\"S\":{:?}}}",
        positions(a),
        positions(rows),
        forbidden,
        positions(sums)
    );
}

// Her çevrimsel sınıftaki ilk ikili kelimeyi özyinelemeyle üretiriz.
// Önek yinelenebilir ya da daha küçük bir son basamakla uzayabilir.
fn necklaces(p: u32, index: u32, period: u32, left: u32, set: Mask, apply: &mut impl FnMut(Mask)) {
    if left == 0 {
        // Dönüş sınıfının en büyük sözcüğü 0 ile biter. Kalan bütün
        // dönüşler canonical içinde ayrıca karşılaştırılır.
        apply(set);
        return;
    }
    if index + left >= p {
        return;
    }
    if set & bit(index - period) != 0 {
        necklaces(p, index + 1, period, left - 1, set | bit(index), apply);
        necklaces(p, index + 1, index + 1, left, set, apply);
    } else {
        necklaces(p, index + 1, period, left, set, apply);
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let p: u32 = args[1].parse().unwrap();
    let interior = args.iter().any(|s| s == "--interior");
    assert!(p >= 11 && p <= 61 && (2..p).all(|d| p % d != 0));
    if args.iter().any(|s| s == "--frontier") {
        return frontier::run(p);
    }
    for x in 3..=(p + 1) / 2 {
        let plans: Vec<_> = (3..=p / 3)
            .filter_map(|n| {
                let mut sizes: Vec<_> = (n..=p - 2 * n)
                    .filter(|&m| x == m.min(p + 4 - m - n))
                    .collect();
                if !interior {
                    sizes.retain(|&m| m == p - 2 * n);
                }
                if sizes.is_empty() {
                    None
                } else {
                    Some((Search::new(p, n, x), sizes))
                }
            })
            .collect();
        if plans.is_empty() {
            continue;
        }
        let mut plans = plans;
        let start = Instant::now();
        necklaces(p, 2, 1, x - 2, 3, &mut |set| {
            if canonical(set, p) {
                for (plan, sizes) in plans.iter_mut() {
                    if let Some((rows, t)) = plan.try_set(set) {
                        print_witness(p, sizes[0], set, rows, t);
                        std::process::exit(0);
                    }
                }
            }
        });
        for (plan, sizes) in &plans {
            for m in sizes {
                let s = &plan.counts;
                println!("{{\"p\":{p},\"n\":{},\"m\":{m},\"x\":{x},\"status\":\"UNSAT\",\"classes\":{},\"pairs\":{},\"nodes\":{},\"leaves\":{}}}",plan.n,s.classes,s.pairs,s.nodes,s.leaves);
            }
        }
        eprintln!("p={p} x={x} {:.3}s", start.elapsed().as_secs_f64());
    }
}
