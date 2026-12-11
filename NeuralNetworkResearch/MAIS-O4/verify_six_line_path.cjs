"use strict";

const assert = require("node:assert/strict");
const {rowGainUpper, ratioScale, ratioCeiling, gainScale} = require("./verify_pentagon_orientation.cjs");

// At the unique positive adjacent edge, the four positive distance-two
// edges complete a path. The five directed length ratios on a path are
// independent. A row at an interior vertex couples just two consecutive ratios.
function verifyPath(qHi, adjacent, distanceTwo, floor) {
  const bins = 128;
  const gainUpper = rowGainUpper(0n, qHi, 96);
  const ratios = (correlation) => Array.from({length: bins}, (_, i) => {
    // The ratio parameter is r_next / (r_current + r_next).
    const forward = BigInt(correlation * ratioScale * i) / BigInt(1000 * (bins-i));
    const reverse = BigInt(correlation * ratioScale * (bins-i-1)) / BigInt(1000 * (i+1));
    return [Math.min(Number(forward), ratioCeiling), Math.min(Number(reverse), ratioCeiling)];
  });
  const edges = [distanceTwo, distanceTwo, adjacent, distanceTwo, distanceTwo].map(ratios);
  let prefix = edges[0].map(([forward]) => gainUpper([forward]));
  for (let edge = 1; edge < edges.length; edge++) {
    prefix = edges[edge].map(([forward]) => Math.max(...edges[edge-1].map(([,reverse], i) =>
      prefix[i] + gainUpper([reverse, forward]))));
  }
  const gain = Math.max(...prefix.map((value, i) => value + gainUpper([edges.at(-1)[i][1]])));
  assert(BigInt(2 * gainScale - gain) * 10000n >= BigInt(gainScale) * BigInt(floor));
  console.log("six-line path", {qHi: Number(qHi)/1000, adjacent, distanceTwo, bins, floor: floor/10000});
}

verifyPath(20n, 860, 493, 4178);
verifyPath(9n, 814, 432, 3475);
