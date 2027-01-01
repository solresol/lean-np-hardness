import LeanNPHardness.CNFChain
import LeanNPHardness.CNFPairedUnarySize

/-!
# Unary size of the exact-three chain for a single clause

Each link doubles the source variable and writes two consecutive fresh
variables. The five remaining clauses depend only on the original width.
Count the symbols before the converter writes the binary output.
-/

namespace LeanNPHardness.CNF.Chain

/-- At previous fresh index `p`, a link uses twice the source literal's
unary length plus `2p + 4` symbols. The next link starts at `p + 2`. -/
theorem unary_chain_length (p : ℕ) (c : Clause ℕ) :
    (Unary.encode (chain p c)).length =
      2 * (c.flatMap Unary.encodeLiteral).length + 2 * c.length ^ 2 +
        (2 * p + 2) * c.length := by
  induction c generalizing p with
  | nil => simp [chain]
  | cons l ls ih =>
    rw [chain, Unary.encode_cons, List.length_append, ih]
    cases l <;>
      simp only [Unary.encodeClause, List.flatMap_cons, List.flatMap_nil, Literal.double,
        Unary.encodeLiteral, List.length_append, List.length_cons, List.length_replicate,
        List.length_nil] <;> ring

/-- Exact unary output size for any single clause, including the empty clause.
The two opening rows and three closing rows contribute `18n + 69` symbols.
The original unary length already includes one clause terminator. -/
theorem unary_chainThree_singleton_length (c : Clause ℕ) :
    (Unary.encode (chainThree [c])).length =
      2 * c.length ^ 2 + 26 * c.length + 2 * (Unary.encode [c]).length + 67 := by
  simp only [chainThree, out, block, tail, Unary.encode_cons, Unary.encode_append,
    Unary.encode_nil, List.length_append, unary_chain_length, Unary.encodeClause,
    List.flatMap_cons, List.flatMap_nil, Unary.encodeLiteral, List.length_cons,
    List.length_replicate, List.length_nil]
  ring

/-- On the paired range, the second unary word is at least ten times as
long as the first. The additive bound is attained at every odd width. -/
theorem unary_chainThree_positivePairedRange_length_lower (n : ℕ) :
    let f := Formula.denseRename [Clause.positivePairedRange n]
    10 * (Unary.encode f).length + 22 * n + 57 ≤ (Unary.encode (chainThree f)).length := by
  intro f
  have size := unary_chainThree_singleton_length (Clause.positivePairedRange n)
  rw [Clause.length_positivePairedRange, ← Formula.denseRename_positivePairedRange] at size
  dsimp [f]
  rw [size, Formula.denseRename_positivePairedRange_unary_length]
  have bound := four_mul_le_sq_add (n / 2 + 1) ((n + 1) / 2)
  rw [show n / 2 + 1 + (n + 1) / 2 = n + 1 by omega] at bound
  ring_nf at bound ⊢
  omega

end LeanNPHardness.CNF.Chain
