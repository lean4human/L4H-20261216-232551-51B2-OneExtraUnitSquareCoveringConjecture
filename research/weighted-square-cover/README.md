# Weighted section estimates for square coverings

The written argument for the one-extra-square conjecture uses a weighted grid at order seven and strip estimates at very large orders. Lean checks the arithmetic converting the weighted perimeter estimates into a contradiction at order seven. It also checks the constant 9,100,000 assuming the section and strip inequalities. [Arithmetic in Lean](SevenPerimeter.lean)

The integer replay implements the order-seven search on the published samples. It uses exact integer division, rounds section lengths upwards, and accepts a box when the resulting sum of length and sample weight is at most 3.36. The published Python replay visited 27,753 boxes, with deepest depth 11. Lean's evaluator also returns `true` for the complete search. The continuous section bounds and their use to justify the entire search for arbitrary rotations still require formalization. [Lean replay](SevenWeightReplay.lean)

Lean also proves the midpoint projection bound used to retain samples. A displacement of length at most one, a half-angle parameter change at most $b$, and coordinate errors at most $a$ enlarge each projection bound by at most $2b+3a/2$. [Projection estimate](ProjectionEnclosure.lean)

## Inward corners and strip offsets

Lean checks that each point of a unit tile outside its four inward corner squares admits an inward half-disk, using the frozen tile-membership predicate. The unit normal is one of the four rotated tile directions. The projection of a corner square of side $d$ onto any offset axis has length at most $\sqrt{2}d$. In the updated strip calculation, the rounded-neighborhood estimate allows at most 39 labeled vertices and the arithmetic leaves more than 0.3747 of the original offset interval. With the strip energy and section bounds as hypotheses, the resulting order is less than 2,117,598. [Lean checks](CornerGeometry.lean) · [Projected-corner argument](https://github.com/lean4human/L4H-20261216-232551-51B2-OneExtraUnitSquareCoveringConjecture/issues/2#issuecomment-7934993761)

For a check with direction cosines $3/5$ and $4/5$, the point with tile coordinates $(1/2,1/4)$ is on a side and outside the corner squares of side $0.0068$. Moving in the inward normal direction by that radius changes its first tile coordinate to $0.4932$. Moving outward gives $0.5068$ and exits the tile. The corner projection in the same direction is $0.00952$, below the adopted collar bound $0.009622$.

The global estimate still depends on the strip construction, area charging and section inequality. The intermediate orders and the full conjecture remain open.

AlyciaBHZ developed the weighted search and the strip argument. The method uses the grid construction of Sira Sriswasdi and the earlier section estimates for orders five and six. This branch adapts the published integer search under CC BY 4.0. The new Lean code and explanation are also available under CC BY 4.0. [Weighted grid and strips](https://github.com/lean4human/L4H-20261216-232551-51B2-OneExtraUnitSquareCoveringConjecture/issues/2#issuecomment-7897413984) · [Earlier section estimates](https://github.com/lean4human/L4H-20261216-232551-51B2-OneExtraUnitSquareCoveringConjecture/issues/2#issuecomment-7879530180) · [Grid construction](https://arxiv.org/pdf/2609.15876v1)

From the topic root, use the pinned Lean 4.35.0 and Mathlib environment.

```sh
cd lean/environment
lake env sh -eu -c '
  research=../../research/weighted-square-cover
  export LEAN_PATH="$research:$LEAN_PATH"
  lean --trust=0 -DwarningAsError=true --root=../targets/proposition -o "$research/Target.olean" ../targets/proposition/Target.lean
  lean --trust=0 -DwarningAsError=true --root="$research" "$research/CornerGeometry.lean"
  lean --trust=0 -DwarningAsError=true --root="$research" "$research/SevenPerimeter.lean"
  lean --trust=0 -DwarningAsError=true --root="$research" "$research/ProjectionEnclosure.lean"
  lean --trust=0 -DwarningAsError=true --root="$research" "$research/SevenWeightReplay.lean"
'
```
