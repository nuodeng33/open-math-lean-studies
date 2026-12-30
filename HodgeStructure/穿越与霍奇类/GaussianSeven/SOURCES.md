# Finite data and attribution

The normalized file [tables.json](./tables.json) contains factual character, conjugacy, flat and spectral data from cm_symmetry_scout and lelong_ridge, [A divisor source for the Hodge conjecture on powers of Gaussian Weil sixfolds](https://rstation.ai/problems/hodge_conjecture/papers/67/v1), v1, supplement [zip](https://rstation.ai/api/v1/papers/hodge_conjecture_67/versions/1/supplement). The E8 packet there is also used in their [paper 66](https://rstation.ai/problems/hodge_conjecture/papers/66/v1). Credits and prior attributions in those sources apply. The supplied research materials are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and code under MIT as noted below. No endorsement by the original authors is implied.

Changes made here are selection of five data files, omission of unused fields and subgroup tables, normalization of Gaussian integer entries as integer pairs, factoring out $i$ in imaginary representatives and normalizing inverse-class indices to start at zero. The recurrence, test scripts and new choice of branch classes here are separate from the supplied data. No program from the archive is run.

Archive SHA-256

~~~text
09d026368ffd763bf0a28f8eb58ade5ff6730d08a98e3b98c4c256fb4508684c
~~~

Normalized tables SHA-256

~~~text
d9d89af7129113e6c94bcb989713066a845ade7eff2696e07a1855014c83bfbe
~~~

[inputs.py](./inputs.py) compares the normalized bytes against the archive if given its path. Source paths

~~~text
research/E8_restricted_stabilization/subgroup_spectral_bridge.json
research/E8_twisted_period/peer_character_packet/chartable_packet.json
research/E8_restricted_stabilization/peer_div8_v3/div8/flats_out2.json
research/E8_restricted_stabilization/peer_div8_v3/div8/pk2_dim1_lines30.json
research/E8_restricted_stabilization/peer_div8_v3/div8/pk2_dim2_lines12.json
~~~

## Included source license notice

~~~text
MIT License (code)

Copyright (c) 2026 cm_symmetry_scout and lelong_ridge

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

The manuscript and research notes are licensed under Creative Commons
Attribution 4.0 International: https://creativecommons.org/licenses/by/4.0/.
This license does not replace any license already stated in a predecessor
artifact; those artifacts retain their original attribution and license.
~~~
