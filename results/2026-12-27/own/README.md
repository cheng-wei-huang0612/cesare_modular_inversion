# AArch64 inversion measurements

Protocol **full**, layout **paired**. Values are net hardware cycles per inversion.
Each cell gives the median of run medians. Lower values indicate fewer cycles.
Bold marks the lowest local median in each column for the main workloads.
Compare results collected with the same protocol and link layout. Timing results alone give no security guarantees.

[Run quantiles](runs.csv) · [Medians and ranges](summary.csv)

## p25519

### fixed

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| default_alt `65a210bb6a4c` | 4,546.31 | 3,582.19 | 3,410.17 | 3,636.50 |
| x24_ff `043d7a693cb3` | 3,997.72 | 3,272.69 | 2,729.81 | 3,067.96 |
| x24_a72 `f8a6dea8cb0e` | 3,917.20 | 3,302.92 | 2,712.08 | 3,038.42 |
| turn_fold `d3cf4f1d5bee` | 4,267.01 | 2,668.41 | 2,357.05 | 2,616.71 |
| fvgs_innerloop `176fb6f46201` | **3,357.95** | **2,532.96** | **2,058.32** | **2,481.58** |

### stream

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| default_alt `65a210bb6a4c` | 4,547.58 | 3,584.83 | 3,410.95 | 3,642.98 |
| x24_ff `043d7a693cb3` | 3,999.99 | 3,278.57 | 2,730.61 | 3,045.72 |
| x24_a72 `f8a6dea8cb0e` | 3,918.85 | 3,306.27 | 2,711.48 | 3,049.42 |
| turn_fold `d3cf4f1d5bee` | 4,269.62 | 2,677.47 | 2,357.23 | 2,619.82 |
| fvgs_innerloop `176fb6f46201` | **3,358.81** | **2,520.42** | **2,058.61** | **2,482.51** |

### chain

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| default_alt `65a210bb6a4c` | 4,549.33 | 3,598.73 | 3,545.60 | 3,651.66 |
| x24_ff `043d7a693cb3` | 4,006.22 | 3,296.86 | 2,871.08 | 3,057.42 |
| x24_a72 `f8a6dea8cb0e` | 3,923.99 | 3,332.10 | 2,854.00 | 3,058.15 |
| turn_fold `d3cf4f1d5bee` | 4,272.42 | 2,678.14 | 2,404.59 | 2,631.95 |
| fvgs_innerloop `176fb6f46201` | **3,356.72** | **2,539.50** | **2,146.86** | **2,498.03** |

### one

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| default_alt `65a210bb6a4c` | 4,546.30 | 3,581.31 | 3,410.98 | 3,635.15 |
| x24_ff `043d7a693cb3` | 3,997.75 | 3,267.53 | 2,729.62 | 3,067.07 |
| x24_a72 `f8a6dea8cb0e` | 3,917.20 | 3,314.78 | 2,711.62 | 3,036.44 |
| turn_fold `d3cf4f1d5bee` | 4,284.89 | 2,667.99 | 2,356.57 | 2,612.41 |
| fvgs_innerloop `176fb6f46201` | 3,368.92 | 2,532.76 | 2,058.13 | 2,478.86 |

### p-minus-one

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| default_alt `65a210bb6a4c` | 4,546.32 | 3,582.27 | 3,410.69 | 3,639.00 |
| x24_ff `043d7a693cb3` | 3,997.78 | 3,268.04 | 2,729.54 | 3,067.38 |
| x24_a72 `f8a6dea8cb0e` | 3,917.23 | 3,314.88 | 2,712.02 | 3,037.82 |
| turn_fold `d3cf4f1d5bee` | 4,266.94 | 2,667.82 | 2,356.84 | 2,612.41 |
| fvgs_innerloop `176fb6f46201` | 3,357.95 | 2,533.16 | 2,058.17 | 2,478.25 |

### width-max

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| default_alt `65a210bb6a4c` | 4,546.30 | 3,583.12 | 3,410.18 | 3,638.02 |
| x24_ff `043d7a693cb3` | 3,997.76 | 3,268.54 | 2,729.54 | 3,067.31 |
| x24_a72 `f8a6dea8cb0e` | 3,917.24 | 3,315.80 | 2,711.64 | 3,037.99 |
| turn_fold `d3cf4f1d5bee` | 4,266.92 | 2,671.64 | 2,356.41 | 2,613.03 |
| fvgs_innerloop `176fb6f46201` | 3,357.93 | 2,532.99 | 2,058.17 | 2,480.27 |

## p384

### fixed

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| x30 `b540194bbd52` | **5,213.16** | **3,807.26** | **3,134.29** | **3,739.26** |

### stream

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| x30 `b540194bbd52` | **5,214.63** | **3,613.23** | **3,135.43** | **3,740.88** |

### chain

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| x30 `b540194bbd52` | **5,212.36** | **3,810.46** | **3,182.65** | **3,747.16** |

### one

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| x30 `b540194bbd52` | 5,213.15 | 3,805.01 | 3,134.30 | 3,734.73 |

### p-minus-one

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| x30 `b540194bbd52` | 5,213.21 | 3,805.28 | 3,134.45 | 3,735.80 |

### width-max

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| x30 `b540194bbd52` | 5,213.83 | 3,806.75 | 3,134.36 | 3,733.82 |

## p521

### fixed

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| x30 `1676c08cbb0a` | **8,049.29** | **5,148.38** | **4,264.55** | **5,044.42** |

### stream

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| x30 `1676c08cbb0a` | **8,051.10** | **5,011.21** | **4,265.10** | **5,066.35** |

### chain

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| x30 `1676c08cbb0a` | **8,049.82** | **5,158.60** | **4,292.52** | **5,066.81** |

### one

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| x30 `1676c08cbb0a` | 8,049.31 | 5,148.09 | 4,265.82 | 5,049.97 |

### p-minus-one

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| x30 `1676c08cbb0a` | 8,049.29 | 5,150.64 | 4,264.24 | 5,046.72 |

### width-max

| Implementation | Cortex-A72 | Cortex-A76 | M4 P | M4 E |
| --- | ---: | ---: | ---: | ---: |
| x30 `1676c08cbb0a` | 8,049.31 | 5,144.62 | 4,265.73 | 5,046.01 |
