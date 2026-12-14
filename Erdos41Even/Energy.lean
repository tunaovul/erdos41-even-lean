import Erdos41Even.Defs

/-!
# Erdős #41 for even `h`: the energy bound

`disjoint_pair_inj`: under `NtupleCondition A (2 * k)`, two pairs `(X, Y)`, `(X', Y')` of
`k`-multisets of `A`, each pair without a common element, with `sig X - sig Y = sig X' - sig Y'`
are equal.

`energy_le`: for a finset `F ⊆ A` and `W ≥ 1`, the number of pairs of `(r + 1)`-multisets of
`F` whose sums have the same quotient by `W` is at most `2 * W + F.card * (F.sym r).card ^ 2`.
Pairs without a common element are counted by their difference of sums, which lies in
`(-W, W)` (`disjoint_pair_inj`). Pairs with a common element `a` are `(a ::ₛ X₁, a ::ₛ Y₁)`.
-/

namespace Erdos41Even
open Finset

theorem disjoint_pair_inj {A : Set ℕ} {k : ℕ} (hB : Erdos41.NtupleCondition A (2 * k))
    {X Y X' Y' : Sym ℕ k} (hX : ∀ a ∈ X, a ∈ A) (hY : ∀ a ∈ Y, a ∈ A)
    (hX' : ∀ a ∈ X', a ∈ A) (hY' : ∀ a ∈ Y', a ∈ A)
    (hXY : ∀ a ∈ X, a ∉ Y) (hXY' : ∀ a ∈ X', a ∉ Y')
    (h : sig X + sig Y' = sig X' + sig Y) : X = X' ∧ Y = Y' := by
  classical
  have hcX : Multiset.card (X : Multiset ℕ) = k := X.2
  have hcY : Multiset.card (Y : Multiset ℕ) = k := Y.2
  have hcX' : Multiset.card (X' : Multiset ℕ) = k := X'.2
  have hcY' : Multiset.card (Y' : Multiset ℕ) = k := Y'.2
  have hE : (X : Multiset ℕ) + (Y' : Multiset ℕ) = (X' : Multiset ℕ) + (Y : Multiset ℕ) := by
    apply hB
    · intro i hi
      rcases Multiset.mem_add.1 hi with h1 | h1
      · exact hX i (Sym.mem_coe.1 h1)
      · exact hY' i (Sym.mem_coe.1 h1)
    · intro i hi
      rcases Multiset.mem_add.1 hi with h1 | h1
      · exact hX' i (Sym.mem_coe.1 h1)
      · exact hY i (Sym.mem_coe.1 h1)
    · rw [Multiset.card_add, hcX, hcY']; omega
    · rw [Multiset.card_add, hcX', hcY]; omega
    · rw [Multiset.sum_add, Multiset.sum_add]; exact h
  have hc : ∀ a : ℕ, Multiset.count a (X : Multiset ℕ) + Multiset.count a (Y' : Multiset ℕ)
      = Multiset.count a (X' : Multiset ℕ) + Multiset.count a (Y : Multiset ℕ) := by
    intro a
    have h1 := congrArg (Multiset.count a) hE
    rw [Multiset.count_add, Multiset.count_add] at h1
    exact h1
  have hXeq : (X : Multiset ℕ) = (X' : Multiset ℕ) := by
    refine Multiset.ext.2 (fun a => ?_)
    have hca := hc a
    by_cases ha : a ∈ X
    · have h1 : Multiset.count a (Y : Multiset ℕ) = 0 :=
        Multiset.count_eq_zero_of_notMem (fun hm => hXY a ha (Sym.mem_coe.1 hm))
      have h2 : 0 < Multiset.count a (X : Multiset ℕ) := Multiset.count_pos.2 (Sym.mem_coe.2 ha)
      have h3 : 0 < Multiset.count a (X' : Multiset ℕ) := by omega
      have h4 : Multiset.count a (Y' : Multiset ℕ) = 0 :=
        Multiset.count_eq_zero_of_notMem
          (fun hm => hXY' a (Sym.mem_coe.1 (Multiset.count_pos.1 h3)) (Sym.mem_coe.1 hm))
      omega
    · have h1 : Multiset.count a (X : Multiset ℕ) = 0 :=
        Multiset.count_eq_zero_of_notMem (fun hm => ha (Sym.mem_coe.1 hm))
      by_cases ha' : a ∈ X'
      · have h3 : 0 < Multiset.count a (X' : Multiset ℕ) :=
          Multiset.count_pos.2 (Sym.mem_coe.2 ha')
        have h4 : Multiset.count a (Y' : Multiset ℕ) = 0 :=
          Multiset.count_eq_zero_of_notMem (fun hm => hXY' a ha' (Sym.mem_coe.1 hm))
        omega
      · have h3 : Multiset.count a (X' : Multiset ℕ) = 0 :=
          Multiset.count_eq_zero_of_notMem (fun hm => ha' (Sym.mem_coe.1 hm))
        omega
  have hYeq : (Y : Multiset ℕ) = (Y' : Multiset ℕ) := by
    rw [hXeq] at hE
    exact (add_left_cancel hE).symm
  exact ⟨Sym.coe_injective hXeq, Sym.coe_injective hYeq⟩

/-- Equal quotients by `W ≥ 1` force the two numbers to be less than `W` apart. -/
theorem energy_div_eq_lt {W x y : ℕ} (hW : 1 ≤ W) (h : x / W = y / W) :
    x < y + W ∧ y < x + W := by
  have h1 := Nat.div_add_mod x W
  have h2 := Nat.div_add_mod y W
  have h3 : x % W < W := Nat.mod_lt x hW
  have h4 : y % W < W := Nat.mod_lt y hW
  rw [h] at h1
  generalize W * (y / W) = q at h1 h2
  omega

theorem energy_le {A : Set ℕ} {r : ℕ} (hB : Erdos41.NtupleCondition A (2 * (r + 1)))
    (F : Finset ℕ) (hF : ∀ a ∈ F, a ∈ A) (W : ℕ) (hW : 1 ≤ W) :
    ((F.sym (r + 1) ×ˢ F.sym (r + 1)).filter (fun p => sig p.1 / W = sig p.2 / W)).card
      ≤ 2 * W + F.card * (F.sym r).card ^ 2 := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (F.sym (r + 1) ×ˢ F.sym (r + 1)).filter (fun p => sig p.1 / W = sig p.2 / W))
    (fun p : Sym ℕ (r + 1) × Sym ℕ (r + 1) => ∃ a, a ∈ p.1 ∧ a ∈ p.2)
  rw [← hsplit, add_comm (2 * W)]
  refine add_le_add ?_ ?_
  · -- pairs with a common element
    have hsub : ((F.sym (r + 1) ×ˢ F.sym (r + 1)).filter
          (fun p => sig p.1 / W = sig p.2 / W)).filter
          (fun p : Sym ℕ (r + 1) × Sym ℕ (r + 1) => ∃ a, a ∈ p.1 ∧ a ∈ p.2) ⊆
        (F ×ˢ (F.sym r ×ˢ F.sym r)).image
          (fun t : ℕ × Sym ℕ r × Sym ℕ r => (Sym.cons t.1 t.2.1, Sym.cons t.1 t.2.2)) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨⟨h1, h2⟩, _⟩, a, ha1, ha2⟩ := hp
      obtain ⟨X₁, hX₁⟩ := Sym.exists_cons_of_mem ha1
      obtain ⟨Y₁, hY₁⟩ := Sym.exists_cons_of_mem ha2
      rw [Finset.mem_sym_iff] at h1 h2
      rw [Finset.mem_image]
      refine ⟨(a, X₁, Y₁), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_product, Finset.mem_sym_iff, Finset.mem_sym_iff]
        refine ⟨h1 a ha1, fun b hb => h1 b ?_, fun b hb => h2 b ?_⟩
        · rw [hX₁]; exact Sym.mem_cons.2 (Or.inr hb)
        · rw [hY₁]; exact Sym.mem_cons.2 (Or.inr hb)
      · exact Prod.ext hX₁.symm hY₁.symm
    calc _ ≤ ((F ×ˢ (F.sym r ×ˢ F.sym r)).image
          (fun t : ℕ × Sym ℕ r × Sym ℕ r => (Sym.cons t.1 t.2.1, Sym.cons t.1 t.2.2))).card :=
          Finset.card_le_card hsub
      _ ≤ (F ×ˢ (F.sym r ×ˢ F.sym r)).card := Finset.card_image_le
      _ = F.card * (F.sym r).card ^ 2 := by
          rw [Finset.card_product, Finset.card_product, sq]
  · -- pairs without a common element
    have hcard : (Finset.Ioo (-(W : ℤ)) (W : ℤ)).card ≤ 2 * W := by
      rw [Int.card_Ioo]; omega
    refine le_trans (Finset.card_le_card_of_injOn
      (fun p : Sym ℕ (r + 1) × Sym ℕ (r + 1) => (sig p.1 : ℤ) - (sig p.2 : ℤ)) ?_ ?_) hcard
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hp
      obtain ⟨⟨_, hq⟩, _⟩ := hp
      have hlt := energy_div_eq_lt hW hq
      rw [Finset.mem_coe, Finset.mem_Ioo]
      show -(W : ℤ) < (sig p.1 : ℤ) - (sig p.2 : ℤ) ∧ (sig p.1 : ℤ) - (sig p.2 : ℤ) < (W : ℤ)
      omega
    · intro p hp p' hp' hpp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hp hp'
      obtain ⟨⟨⟨h1, h2⟩, _⟩, hd⟩ := hp
      obtain ⟨⟨⟨h1', h2'⟩, _⟩, hd'⟩ := hp'
      rw [Finset.mem_sym_iff] at h1 h2 h1' h2'
      have hpp' : (sig p.1 : ℤ) - (sig p.2 : ℤ) = (sig p'.1 : ℤ) - (sig p'.2 : ℤ) := hpp
      have hs : sig p.1 + sig p'.2 = sig p'.1 + sig p.2 := by omega
      have hres := disjoint_pair_inj hB (X := p.1) (Y := p.2) (X' := p'.1) (Y' := p'.2)
        (fun a ha => hF a (h1 a ha)) (fun a ha => hF a (h2 a ha))
        (fun a ha => hF a (h1' a ha)) (fun a ha => hF a (h2' a ha))
        (fun a ha ha2 => hd ⟨a, ha, ha2⟩) (fun a ha ha2 => hd' ⟨a, ha, ha2⟩) hs
      exact Prod.ext hres.1 hres.2

end Erdos41Even
