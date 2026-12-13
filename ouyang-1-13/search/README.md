# Deneysel karşı örnek aramaları

Bu dizin, kanıttan önce yapılan deneyleri saklar. Lean teoremleri burada üretilen dosyaları okumaz. Aşağıdaki komutlar ana proje klasöründen çalıştırılır.

## Küçük asallarda Rust taramaları

```sh
cargo test --manifest-path search/Cargo.toml --locked
cargo run --manifest-path search/Cargo.toml --release --locked -- 13 --interior
cargo run --manifest-path search/Cargo.toml --release --locked -- 19 --frontier
python3 verification/check_counts.py
python3 verification/check_frontier.py
```

- `--interior` seçeneği, 3 veya daha fazla satır içeren uygun boyutları inceler. Seçenek verilmezse yalnızca boyut koşulunun eşitlik sınırını tarar. `certificates/exhaustive-*.jsonl` dosyalarında 11 ile 37 arasındaki asallardan 438 boyut üçlüsü var. `check_counts.py` boyutları ve afin dönüşüm sınıflarının sayısını Burnside lemmasıyla karşılaştırır.
- `--frontier` seçeneği, en az 6 satır için bir kesişim zorunluluğundan yararlanır. `certificates/frontier-*.jsonl` dosyalarında 19 ile 47 arasındaki asallardan 529 boyut üçlüsü var. `check_frontier.py` beklenen çevrimsel sınıf sayılarını ve kayıp sınırlarını hesaplar. 53 için başlayan bu ek Rust taraması, genel Lean kanıtı tamamlanınca durduruldu. Burada 53 için deney kaydı sunulmuyor. [53 için Lean aralık denetimi](../Ouyang/Scans/P053.lean) tamamlandı.
- Bu iki kapsam kesişir. Boyut sayılarını toplamak farklı durumların toplam sayısını vermez. Günlük denetimi, deney kodunun her dalını mantıksal olarak doğrulamaz. Sonuç [ana Lean ispatından](../Ouyang/Main.lean) gelir.

## Sezgisel arama

```sh
cargo run --manifest-path search/Cargo.toml --release --locked --bin explore -- 59 61 20 1000 13122026
```

Parametreler sırayla ilk ve son asal sınırı, deneme sayısı, adım sayısı ve rastgele sayı üretecinin başlangıç değeridir. Örnek komut küçük bir denemedir. `certificates/explore-large.jsonl` dosyasında 59 ile 307 arasındaki 47 asal için sonuçlar bulunur. `NO_HIT` yalnızca bu denemelerde ihlal bulunmadığını belirtir.

## SAT ile küçük örnekler

İsteğe bağlı Python betiği için `python-sat` gerekir. Örnek bir çalıştırma aşağıdadır.

```sh
python3 -m venv work/sat
work/sat/bin/python -m pip install python-sat==1.9.dev27
work/sat/bin/python search/avoidance.py --max-prime 13 --interior
```

`SAT` olası bir tanık, `UNSAT` ilgili modelin çözümsüzlüğü, `UNKNOWN` ise verilen bütçeyle bir karara varılamadığı anlamına gelir. Bu sonuçların hiçbiri Lean kanıtına öncül olarak girmez.
