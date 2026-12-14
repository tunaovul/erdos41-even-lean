import Erdos41Even.Statement

/-!
# Erdős #41 for even `h`: definitions shared by the proof files

`cut A N` is `A ∩ [1, N]` as a finset, `cnt A N` its cardinality, `sig X` the sum of a `k`-multiset.
`k`-multisets of a finset `F` are `F.sym k : Finset (Sym ℕ k)`.
-/

namespace Erdos41Even

open Classical in
/-- `A ∩ [1, N]` as a finset. -/
noncomputable def cut (A : Set ℕ) (N : ℕ) : Finset ℕ := (Finset.Icc 1 N).filter (· ∈ A)

/-- The counting function `A(N) = |A ∩ [1, N]|`. -/
noncomputable def cnt (A : Set ℕ) (N : ℕ) : ℕ := (cut A N).card

/-- The sum of a `k`-multiset. -/
def sig {k : ℕ} (X : Sym ℕ k) : ℕ := (X : Multiset ℕ).sum

theorem mem_cut {A : Set ℕ} {N a : ℕ} : a ∈ cut A N ↔ (1 ≤ a ∧ a ≤ N) ∧ a ∈ A := by
  classical
  simp [cut]

theorem cut_mono (A : Set ℕ) {M N : ℕ} (h : M ≤ N) : cut A M ⊆ cut A N := by
  intro a ha
  rw [mem_cut] at ha ⊢
  exact ⟨⟨ha.1.1, ha.1.2.trans h⟩, ha.2⟩

theorem ncard_eq_cnt (A : Set ℕ) (N : ℕ) : (A ∩ Set.Icc 1 N).ncard = cnt A N := by
  rw [cnt, ← Set.ncard_coe_finset]
  congr 1
  ext a
  simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, mem_cut]
  tauto

end Erdos41Even
