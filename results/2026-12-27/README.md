# AArch64 inversion measurements

Protocol **full**, layout **paired**. Values are net hardware cycles per inversion.
Each cell gives the median of run medians. Lower values indicate fewer cycles.
Bold marks the lowest local median in each column for the main workloads.
Variable-time mpz_invert is excluded from the external comparison. Timing results alone give no security guarantees.

[Run quantiles](runs.csv) · [Medians and ranges](summary.csv)

## Local and external medians

Each row compares the lowest median in each group, excluding variable-time mpz_invert.
Savings are 100 × (1 − local / external). Overlap refers to the two ranges of run medians.
Review overlapping ranges and repeat close comparisons before changing a default.

| Field | Core | Workload | Local | External | Cycle savings | Overlap |
| --- | --- | --- | --- | --- | ---: | --- |
| p25519 | M4 E | chain | fvgs_innerloop | s2n | +36.73% | no |
| p25519 | M4 E | fixed | fvgs_innerloop | s2n | +36.45% | no |
| p25519 | M4 E | stream | fvgs_innerloop | s2n | +36.63% | no |
| p25519 | M4 P | chain | fvgs_innerloop | s2n | +22.28% | no |
| p25519 | M4 P | fixed | fvgs_innerloop | s2n | +24.26% | no |
| p25519 | M4 P | stream | fvgs_innerloop | s2n | +24.29% | no |
| p25519 | Cortex-A72 | chain | fvgs_innerloop | s2n | +38.25% | no |
| p25519 | Cortex-A72 | fixed | fvgs_innerloop | s2n | +38.23% | no |
| p25519 | Cortex-A72 | stream | fvgs_innerloop | s2n | +38.24% | no |
| p25519 | Cortex-A76 | chain | fvgs_innerloop | s2n | +51.35% | no |
| p25519 | Cortex-A76 | fixed | fvgs_innerloop | s2n | +51.27% | no |
| p25519 | Cortex-A76 | stream | fvgs_innerloop | s2n | +51.00% | no |
| p384 | M4 E | chain | x30 | s2n | +44.55% | no |
| p384 | M4 E | fixed | x30 | s2n | +44.66% | no |
| p384 | M4 E | stream | x30 | s2n | +44.57% | no |
| p384 | M4 P | chain | x30 | s2n | +29.28% | no |
| p384 | M4 P | fixed | x30 | s2n | +29.90% | no |
| p384 | M4 P | stream | x30 | s2n | +29.84% | no |
| p384 | Cortex-A72 | chain | x30 | s2n | +51.47% | no |
| p384 | Cortex-A72 | fixed | x30 | s2n | +51.47% | no |
| p384 | Cortex-A72 | stream | x30 | s2n | +51.46% | no |
| p384 | Cortex-A76 | chain | x30 | s2n | +61.06% | no |
| p384 | Cortex-A76 | fixed | x30 | s2n | +60.97% | no |
| p384 | Cortex-A76 | stream | x30 | s2n | +62.88% | no |
| p521 | M4 E | chain | x30 | s2n | +50.92% | no |
| p521 | M4 E | fixed | x30 | s2n | +50.99% | no |
| p521 | M4 E | stream | x30 | s2n | +50.95% | no |
| p521 | M4 P | chain | x30 | s2n | +34.12% | no |
| p521 | M4 P | fixed | x30 | s2n | +34.41% | no |
| p521 | M4 P | stream | x30 | s2n | +34.41% | no |
| p521 | Cortex-A72 | chain | x30 | s2n | +53.39% | no |
| p521 | Cortex-A72 | fixed | x30 | s2n | +53.39% | no |
| p521 | Cortex-A72 | stream | x30 | s2n | +53.39% | no |
| p521 | Cortex-A76 | chain | x30 | s2n | +69.27% | no |
| p521 | Cortex-A76 | fixed | x30 | s2n | +69.29% | no |
| p521 | Cortex-A76 | stream | x30 | s2n | +70.09% | no |

## p25519

### fixed

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| default_alt `65a210bb6a4c` | 4,546.51 | 3,584.23 | 3,414.60 | 3,626.42 |
| x24_ff `043d7a693cb3` | 3,998.03 | 3,272.69 | 2,729.90 | 3,055.49 |
| x24_a72 `f8a6dea8cb0e` | 3,917.55 | 3,307.67 | 2,712.55 | 3,033.97 |
| turn_fold `d3cf4f1d5bee` | 4,267.62 | 2,671.62 | 2,358.37 | 2,613.56 |
| fvgs_innerloop `176fb6f46201` | **3,358.26** | **2,532.35** | **2,058.12** | **2,479.21** |
| s2n | 5,436.80 | 5,196.79 | 2,717.36 | 3,901.35 |
| nath | 7,954.69 | 5,506.34 | 2,964.90 | 3,920.21 |
| blst | 8,827.62 | 7,128.71 | 3,897.43 | 5,272.81 |
| libsodium | 10,947.53 | 8,290.68 | 3,782.16 | 6,012.56 |
| crrl | 11,683.70 | 9,260.96 | 5,141.68 | 7,181.68 |
| wolfssl | 27,503.51 | 27,378.47 | 7,095.07 | 10,514.26 |
| mpn_sec_invert | 83,607.49 | 57,078.84 | 29,410.82 | 41,330.88 |
| mpz_invert (variable time) | 4,506.70 | 3,077.46 | 2,592.07 | 2,936.43 |

### stream

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| default_alt `65a210bb6a4c` | 4,547.85 | 3,587.59 | 3,414.84 | 3,636.25 |
| x24_ff `043d7a693cb3` | 4,000.54 | 3,280.22 | 2,730.45 | 3,040.52 |
| x24_a72 `f8a6dea8cb0e` | 3,919.96 | 3,306.45 | 2,711.61 | 3,046.33 |
| turn_fold `d3cf4f1d5bee` | 4,270.18 | 2,679.49 | 2,358.49 | 2,616.70 |
| fvgs_innerloop `176fb6f46201` | **3,359.32** | **2,546.67** | **2,058.36** | **2,479.40** |
| s2n | 5,439.09 | 5,197.11 | 2,718.68 | 3,912.27 |
| nath | 7,956.73 | 5,525.41 | 2,964.26 | 3,965.17 |
| blst | 8,829.14 | 7,130.09 | 3,899.12 | 5,285.13 |
| libsodium | 10,948.40 | 8,290.04 | 3,780.33 | 6,019.85 |
| crrl | 11,685.35 | 9,254.74 | 5,140.00 | 7,203.64 |
| wolfssl | 27,505.45 | 27,377.99 | 7,093.12 | 10,519.69 |
| mpn_sec_invert | 83,610.63 | 57,189.93 | 29,413.55 | 41,128.32 |
| mpz_invert (variable time) | 6,746.09 | 4,644.47 | 3,610.83 | 4,246.31 |

### chain

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| default_alt `65a210bb6a4c` | 4,554.41 | 3,604.47 | 3,547.14 | 3,647.91 |
| x24_ff `043d7a693cb3` | 4,011.41 | 3,279.40 | 2,871.09 | 3,054.41 |
| x24_a72 `f8a6dea8cb0e` | 3,929.00 | 3,322.19 | 2,853.81 | 3,053.43 |
| turn_fold `d3cf4f1d5bee` | 4,277.73 | 2,683.20 | 2,404.89 | 2,628.98 |
| fvgs_innerloop `176fb6f46201` | **3,362.74** | **2,539.00** | **2,147.62** | **2,494.64** |
| s2n | 5,445.58 | 5,219.11 | 2,763.25 | 3,942.69 |
| nath | 7,957.19 | 5,509.11 | 3,005.10 | 3,966.48 |
| blst | 8,826.98 | 7,156.72 | 3,941.04 | 5,281.08 |
| libsodium | 10,951.50 | 8,296.44 | 3,799.53 | 6,017.73 |
| crrl | 11,688.49 | 9,272.62 | 5,184.82 | 7,193.81 |
| wolfssl | 27,507.11 | 27,399.60 | 7,148.35 | 10,523.73 |
| mpn_sec_invert | 83,610.24 | 57,129.23 | 29,442.94 | 41,144.97 |
| mpz_invert (variable time) | 4,531.88 | 3,161.95 | 2,621.94 | 2,959.14 |

### one

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| default_alt `65a210bb6a4c` | 4,546.50 | 3,584.50 | 3,413.70 | 3,668.26 |
| x24_ff `043d7a693cb3` | 3,997.92 | 3,273.06 | 2,729.69 | 3,087.09 |
| x24_a72 `f8a6dea8cb0e` | 3,917.50 | 3,310.38 | 2,713.05 | 3,069.86 |
| turn_fold `d3cf4f1d5bee` | 4,267.64 | 2,670.99 | 2,358.36 | 2,643.71 |
| fvgs_innerloop `176fb6f46201` | 3,358.20 | 2,532.08 | 2,058.26 | 2,508.04 |
| s2n | 5,436.63 | 5,196.59 | 2,716.83 | 3,945.44 |
| nath | 7,954.35 | 5,506.67 | 2,964.68 | 3,994.44 |
| blst | 8,827.54 | 7,128.69 | 3,898.50 | 5,332.08 |
| libsodium | 10,947.47 | 8,289.58 | 3,774.49 | 6,084.02 |
| crrl | 11,683.59 | 9,260.55 | 5,132.73 | 7,258.75 |
| wolfssl | 27,508.15 | 27,377.40 | 7,081.94 | 10,627.83 |
| mpn_sec_invert | 83,606.39 | 57,099.08 | 29,411.28 | 41,636.42 |
| mpz_invert (variable time) | 601.14 | 398.94 | 138.09 | 257.77 |

### p-minus-one

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| default_alt `65a210bb6a4c` | 4,546.49 | 3,585.53 | 3,413.74 | 3,632.91 |
| x24_ff `043d7a693cb3` | 3,997.91 | 3,274.66 | 2,729.73 | 3,068.88 |
| x24_a72 `f8a6dea8cb0e` | 3,917.52 | 3,309.82 | 2,712.42 | 3,038.33 |
| turn_fold `d3cf4f1d5bee` | 4,267.72 | 2,673.28 | 2,358.36 | 2,618.88 |
| fvgs_innerloop `176fb6f46201` | 3,358.20 | 2,533.37 | 2,058.22 | 2,482.31 |
| s2n | 5,436.81 | 5,199.11 | 2,717.48 | 3,909.66 |
| nath | 7,954.31 | 5,508.02 | 2,964.75 | 3,934.82 |
| blst | 8,827.60 | 7,128.93 | 3,898.60 | 5,277.58 |
| libsodium | 10,947.60 | 8,290.70 | 3,773.68 | 6,024.49 |
| crrl | 11,683.57 | 9,261.76 | 5,132.98 | 7,201.67 |
| wolfssl | 27,502.59 | 27,379.30 | 7,082.92 | 10,532.18 |
| mpn_sec_invert | 83,609.59 | 57,108.61 | 29,408.79 | 41,160.13 |
| mpz_invert (variable time) | 906.95 | 505.22 | 178.34 | 318.36 |

## p384

### fixed

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| x30 `b540194bbd52` | **5,213.78** | **3,810.73** | **3,134.56** | **3,744.88** |
| s2n | 10,742.84 | 9,763.87 | 4,471.61 | 6,766.72 |
| mpn_sec_invert | 149,169.43 | 103,722.98 | 50,344.64 | 76,494.59 |
| mpz_invert (variable time) | 6,535.82 | 4,863.98 | 4,000.91 | 4,545.48 |

### stream

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| x30 `b540194bbd52` | **5,215.34** | **3,624.74** | **3,135.33** | **3,764.03** |
| s2n | 10,744.76 | 9,765.10 | 4,468.66 | 6,790.27 |
| mpn_sec_invert | 149,177.49 | 103,759.41 | 50,426.52 | 76,702.64 |
| mpz_invert (variable time) | 10,003.23 | 7,156.32 | 5,543.24 | 6,455.44 |

### chain

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| x30 `b540194bbd52` | **5,212.69** | **3,804.54** | **3,182.76** | **3,758.82** |
| s2n | 10,741.83 | 9,770.75 | 4,500.26 | 6,779.17 |
| mpn_sec_invert | 149,171.65 | 103,758.61 | 50,555.84 | 76,632.74 |
| mpz_invert (variable time) | 6,554.68 | 4,933.16 | 4,025.54 | 4,597.73 |

### one

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| x30 `b540194bbd52` | 5,214.27 | 3,808.16 | 3,134.93 | 3,751.91 |
| s2n | 10,742.82 | 9,763.82 | 4,472.97 | 6,780.49 |
| mpn_sec_invert | 149,167.56 | 103,972.28 | 50,465.81 | 76,625.81 |
| mpz_invert (variable time) | 652.42 | 431.52 | 149.01 | 275.60 |

### p-minus-one

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| x30 `b540194bbd52` | 5,214.31 | 3,807.79 | 3,134.95 | 3,756.19 |
| s2n | 10,742.70 | 9,762.62 | 4,474.03 | 6,780.36 |
| mpn_sec_invert | 149,167.11 | 103,744.00 | 50,522.57 | 76,641.34 |
| mpz_invert (variable time) | 1,014.30 | 543.21 | 193.88 | 343.13 |

## p521

### fixed

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| x30 `1676c08cbb0a` | **8,050.18** | **5,141.36** | **4,264.78** | **5,043.82** |
| s2n | 17,271.18 | 16,741.97 | 6,501.84 | 10,291.44 |
| mpn_sec_invert | 315,882.31 | 224,773.34 | 93,483.10 | 163,663.29 |
| mpz_invert (variable time) | 8,943.33 | 6,917.46 | 5,429.85 | 6,254.40 |

### stream

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| x30 `1676c08cbb0a` | **8,052.23** | **5,008.75** | **4,264.59** | **5,067.60** |
| s2n | 17,274.66 | 16,745.76 | 6,501.44 | 10,330.58 |
| mpn_sec_invert | 315,903.19 | 224,625.31 | 93,389.82 | 163,812.71 |
| mpz_invert (variable time) | 13,509.54 | 9,996.96 | 7,707.45 | 8,759.31 |

### chain

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| x30 `1676c08cbb0a` | **8,050.35** | **5,146.98** | **4,297.75** | **5,061.25** |
| s2n | 17,271.06 | 16,751.08 | 6,523.94 | 10,311.49 |
| mpn_sec_invert | 315,889.06 | 224,543.30 | 93,247.49 | 163,527.02 |
| mpz_invert (variable time) | 9,102.04 | 7,051.85 | 5,465.62 | 6,296.96 |

### one

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| x30 `1676c08cbb0a` | 8,050.40 | 5,140.29 | 4,263.91 | 5,045.89 |
| s2n | 17,271.77 | 16,753.41 | 6,500.25 | 10,296.56 |
| mpn_sec_invert | 315,877.61 | 224,262.88 | 94,467.62 | 163,870.33 |
| mpz_invert (variable time) | 693.78 | 482.07 | 197.43 | 315.12 |

### p-minus-one

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| x30 `1676c08cbb0a` | 8,050.40 | 5,140.37 | 4,264.35 | 5,044.80 |
| s2n | 17,271.71 | 16,762.55 | 6,501.18 | 10,298.14 |
| mpn_sec_invert | 315,883.01 | 225,004.41 | 93,249.04 | 163,855.77 |
| mpz_invert (variable time) | 1,047.63 | 586.42 | 243.28 | 413.95 |
