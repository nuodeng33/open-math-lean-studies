# Three-feature equilateral frontier from activation 0.90 to 0.91

The [row-efficiency comparison](ROW-EFFICIENCY-FRONTIER.md) certifies the equilateral minimum for every cap \(c\ge1/2\) throughout \(9/10\le q\le91/100\). The two interval replays each accept 20 rational slabs of width \(1/4000\) without any adaptive subdivisions. The individual slabs share their endpoints, including the switch between tier tables at \(q=181/200\).

Run the [tangent slab verifier](verify_equilateral_tangent_slab.py) with endpoints `.90 .905` and `.905 .91`, respectively, and the following options for both runs.

~~~text
--row-efficiency --upper-hinge --local-bias-slope 37/20 --tilted-local --tilted-local-box 2/125 7/1000 --activation-polynomial --nonnegative-offset --tied-ratio-cap 16 --merge-efficiency-donors --width 1/4000 --jobs 3
~~~

Append `--efficiency-deficit-tier CUTOFF SLACK --efficiency-split-donor SPREAD` for each line of the corresponding table. The decimals are exact rationals.

## First tier table for activation 0.90 to 0.905

| Cutoff | Slack | Spread |
| --- | --- | --- |
| .52 | .000020 | .006 |
| .465 | .000051 | .011 |
| .425 | .000086 | .016 |
| .3925 | .000119 | .017 |
| .3675 | .000151 | .020 |
| .345 | .000182 | .021 |
| .325 | .000210 | .021 |
| .3075 | .000239 | .023 |
| .29 | .000272 | .024 |
| .27 | .000315 | .025 |
| .245 | .000371 | .027 |
| .2125 | .000445 | .029 |
| .17 | .000570 | .031 |
| .0975 | .000735 | .023 |

## Second tier table for activation 0.905 to 0.91

| Cutoff | Slack | Spread |
| --- | --- | --- |
| .53 | .000015 | .006 |
| .4825 | .000037 | .009 |
| .4475 | .000059 | .012 |
| .4225 | .000082 | .015 |
| .40 | .000103 | .016 |
| .3825 | .000123 | .017 |
| .3675 | .000140 | .020 |
| .355 | .000154 | .019 |
| .345 | .000173 | .021 |
| .3325 | .000188 | .020 |
| .3225 | .000200 | .020 |
| .315 | .000215 | .022 |
| .305 | .000231 | .022 |
| .295 | .000247 | .022 |
| .285 | .000268 | .024 |
| .2725 | .000289 | .023 |
| .26 | .000314 | .025 |
| .245 | .000351 | .027 |
| .2225 | .000401 | .029 |
| .1925 | .000476 | .029 |
| .1475 | .000609 | .032 |
| .0675 | .000717 | .013 |
