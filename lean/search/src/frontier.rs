//! Prune by the required intersection count and count cyclic classes separately.
use super::{bit, low, print_witness, rotate, Mask, Search};
use std::time::Instant;

struct Plan {
    search: Search,
    sizes: Vec<u32>,
    energy: u32,
    run_limit: u32,
    accepted: u64,
}

// n tane (x−1) elemanlı satır, x+n−4 farklı konuma sığmalıdır. Her
// konumun ikili kesişime katkısı r(r−1) olduğundan en ucuz dağılım
// konum başına q veya q+1 elemandır.
fn minimum_energy(x: u32, n: u32) -> u32 {
    let cells = n * (x - 1);
    let slots = x + n - 4;
    let q = cells / slots;
    q * (2 * cells - (q + 1) * slots)
}

fn make_plans(p: u32, x: u32) -> Vec<Plan> {
    let mut plans = Vec::new();
    for n in 6..=p / 3 {
        // Kare sınırı Lean'de kanıtlanmıştır. İki küçük tarafı da büyük
        // olan parametrelerin ayrıca denenmesi gerekmez.
        if x > (n - 2) * (n - 2) {
            continue;
        }
        let sizes: Vec<_> = (n..=p - 2 * n)
            .filter(|&m| x == m.min(p + 4 - m - n))
            .collect();
        if sizes.is_empty() {
            continue;
        }
        let energy = minimum_energy(x, n);
        let minimum_overlap = energy.div_ceil(n * (n - 1));
        let run_limit = (x - minimum_overlap).min(n - 2);
        plans.push(Plan {
            search: Search::new(p, n, x),
            sizes,
            energy,
            run_limit,
            accepted: 0,
        });
    }
    plans
}

// En az n−1 farklı işaretsiz fark gerekir. Her birine bir temsil verip
// kalanları en büyük kesişimlere ayırmak bir üst sınır verir. Bir farkın
// pozitif yöndeki temsil sayısı n−1'i aşamaz.
fn enough_energy(hist: &[u32; 64], x: u32, plan: &Plan) -> bool {
    let n = plan.search.n;
    let mut distinct = n - 1;
    let mut extra = n * (n - 1) / 2 - distinct;
    let mut total = 0;
    for i in (x + 2 - n..x).rev() {
        let count = hist[i as usize].min(distinct);
        let bonus = extra.min(count * (n - 2));
        total += i * (count + bonus);
        distinct -= count;
        extra -= bonus;
        if distinct == 0 {
            return 2 * total >= plan.energy;
        }
    }
    false
}

struct Enumerator {
    p: u32,
    x: u32,
    limit: u32,
    plans: Vec<Plan>,
    by_run: [u64; 64],
    by_min: [u64; 64],
}

impl Enumerator {
    fn accept(&mut self, set: Mask, runs: u32) {
        self.by_run[runs as usize] += 1;
        // Belirli bir adımda en çok kesişim varsa o adımı 1'e taşıyabiliriz.
        // Eşitliklerde tüm yönleri bırakıyoruz. Böylece tam bir sınıfı
        // yanlışlıkla eleme olasılığı ortadan kalkar.
        let p = self.p;
        let x = self.x;
        let max = x - runs;
        let mut hist = [0u32; 64];
        hist[max as usize] = 1;
        for step in 2..=p / 2 {
            let overlap = (set & rotate(set, step, p)).count_ones();
            if overlap > max {
                return;
            }
            hist[overlap as usize] += 1;
        }
        self.by_min[runs as usize] += 1;
        for plan in &mut self.plans {
            if runs > plan.run_limit || !enough_energy(&hist, x, plan) {
                continue;
            }
            plan.accepted += 1;
            if let Some((rows, other)) = plan.search.try_set(set) {
                print_witness(p, plan.sizes[0], set, rows, other);
                std::process::exit(0);
            }
        }
    }

    // Her sabit ağırlıklı ikili kolyenin baştaki bitleri en büyük olan
    // dönüşünü üretiriz. Asal uzunlukta sabit olmayan sözcüklerin tam
    // periyodu p'dir. Geri kalan bütün basamaklar sıfırken, öneki
    // periyodik olarak sürdüren basamaklardan biri 1 ise periyot p olur.
    fn enumerate(&mut self, i: u32, period: u32, left: u32, set: Mask, runs: u32) {
        if left == 0 {
            if (set >> (i - period)) & low(self.p - i) != 0 {
                self.accept(set, runs);
            }
            return;
        }
        if i + left >= self.p {
            return;
        }
        let new_runs = runs + ((set & bit(i - 1) == 0) as u32);
        if new_runs > self.limit {
            return;
        }
        if set & bit(i - period) == 0 {
            self.enumerate(i + 1, period, left, set, runs);
        } else {
            self.enumerate(i + 1, period, left - 1, set | bit(i), new_runs);
            if runs < self.limit {
                self.enumerate(i + 1, i + 1, left, set, runs);
            }
        }
    }
}

pub(super) fn run(p: u32) {
    for x in 6..=(p - 2) / 2 {
        let plans = make_plans(p, x);
        let Some(limit) = plans.iter().map(|v| v.run_limit).max() else {
            continue;
        };
        let mut enumeration = Enumerator {
            p,
            x,
            limit,
            plans,
            by_run: [0; 64],
            by_min: [0; 64],
        };
        let start = Instant::now();
        enumeration.enumerate(2, 1, x - 2, 3, 1);
        let counts = &enumeration.by_run[1..=limit as usize];
        let maxima = &enumeration.by_min[1..=limit as usize];
        for plan in &enumeration.plans {
            let n = plan.search.n;
            let cap = plan.run_limit;
            let stat = &plan.search.counts;
            for m in &plan.sizes {
                println!("{{\"p\":{p},\"n\":{n},\"m\":{m},\"x\":{x},\"status\":\"UNSAT\",\"limit\":{cap},\"counts\":{counts:?},\"maxima\":{maxima:?},\"eligible\":{},\"nodes\":{},\"leaves\":{}}}",plan.accepted,stat.nodes,stat.leaves);
            }
        }
        eprintln!(
            "p={p} x={x} limit={limit} {:.3}s",
            start.elapsed().as_secs_f64()
        );
    }
}
