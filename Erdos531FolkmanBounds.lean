module

public import Erdos531FolkmanBounds.Statement
public import Erdos531FolkmanBounds.Proof

/-!
# Two bounds for Folkman numbers (Erdős #531)

* `Erdos531FolkmanBounds.upper_bound : upperStatement`: for every `k ≥ 2`, every 2-colouring of
  ℕ has `k` distinct positive integers with total at most `tw 3 (200 * k ^ 2)` whose nonempty
  subset sums all have the same colour, that is, `F(k) ≤ tw_3(200k²)`.
* `Erdos531FolkmanBounds.lower_bound : lowerStatement`: for every `k ≥ 10`,
  `F(k) > (k! (k-1)! 2^(2^k) / (32 · 4^k))^(1/(k-1))`.
-/
