# Overall statistics, ordinary Collatz steps, n = 2..100,000,000

Source: `overall_N100000000.csv`, produced by `node experiments/pilot-records-4/collatz_stats.js 100000000`.

| population | count | mean steps/ln n | SD steps/ln n | mean Z | SD Z | within 10.46 ln n | share |
|---|---:|---:|---:|---:|---:|---:|---:|
| all n | 99,999,999 | 10.288097709147692 | 3.780552166969716 | -0.582525559882847 | 15.751753941372410 | 54,233,808 | 0.542338085423381 |
| odd n | 49,999,999 | 10.646710045336750 | 3.827990058834246 | 0.910734449286715 | 15.948528675842210 | 25,401,871 | 0.508037430160749 |

Here `Z = (steps - 10.428 ln n) / sqrt(ln n)`, and `steps` is the ordinary total stopping time
to the first 1. Population standard deviations are used (divide by count, not count-1).
