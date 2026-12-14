import Erdos41Even.Defs

/-!
# Erdős #41 for even `h`: counting lemmas

* `card_sym`, `pow_le_factorial_mul_card_sym`, `card_sym_le_pow`: the number of `n`-multisets of a
  finset `s` is `(s.card + n - 1).choose n`, which lies between `s.card ^ n / n!` and
  `(s.card + n) ^ n`.
* `cnt_pow_le`: the trivial upper bound `A(N) ^ h ≤ h! (h N + 1)` for a `B_h` set.
* `cnt_pow_le_partial`: `A(j n) ^ (r + 1)` is at most `(r + 1)!` times the number of
  `(r + 1)`-multisets of `A ∩ [1, L]` whose sum lies in the first `j` blocks of length
  `(r + 1) n + 1`.
* `sum_card_fiber_eq`, `sum_card_fiber_sq_le`: fibre counts of a map `φ : ι → ℕ` on a finset.
-/

namespace Erdos41Even
open Finset

theorem card_sym (s : Finset ℕ) (n : ℕ) : (s.sym n).card = (s.card + n - 1).choose n := by
  have h1 : ((Finset.univ : Finset s).map (Function.Embedding.subtype _)).sym n = s.sym n := by
    congr 1
    ext a
    simp
  rw [← h1, Finset.sym_map, Finset.card_map, Finset.sym_univ, Finset.card_univ,
    Sym.card_sym_eq_choose, Fintype.card_coe]

theorem pow_le_factorial_mul_card_sym (s : Finset ℕ) (j : ℕ) :
    s.card ^ j ≤ j.factorial * (s.sym j).card := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [card_sym, ← Nat.descFactorial_eq_factorial_mul_choose]
    have h := Nat.pow_sub_le_descFactorial (s.card + j - 1) j
    have e : s.card + j - 1 + 1 - j = s.card := by omega
    rwa [e] at h

theorem card_sym_le_pow (s : Finset ℕ) (j : ℕ) : (s.sym j).card ≤ (s.card + j) ^ j := by
  rw [card_sym]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) j)

/-- A `k`-multiset of a finset bounded by `N` has sum at most `k * N`. -/
theorem count_sig_le {k N : ℕ} {s : Finset ℕ} (hs : ∀ a ∈ s, a ≤ N) {X : Sym ℕ k}
    (hX : X ∈ s.sym k) : sig X ≤ k * N := by
  have h := Multiset.sum_le_card_nsmul (X : Multiset ℕ) N
    (fun x hx => hs x (Finset.mem_sym_iff.1 hX x (Sym.mem_coe.1 hx)))
  rw [Sym.card_coe, smul_eq_mul] at h
  exact h

theorem cnt_pow_le {A : Set ℕ} {h : ℕ} (hB : Erdos41.NtupleCondition A h) (N : ℕ) :
    cnt A N ^ h ≤ h.factorial * (h * N + 1) := by
  have hmaps : Set.MapsTo (sig (k := h)) ((cut A N).sym h : Finset (Sym ℕ h))
      (Finset.range (h * N + 1) : Finset ℕ) := by
    intro X hX
    have hle : sig X ≤ h * N :=
      count_sig_le (fun a ha => (mem_cut.1 ha).1.2) (Finset.mem_coe.1 hX)
    exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hle))
  have hinj : Set.InjOn (sig (k := h)) ((cut A N).sym h : Finset (Sym ℕ h)) := by
    intro X hX Y hY hXY
    have hX' := Finset.mem_sym_iff.1 (Finset.mem_coe.1 hX)
    have hY' := Finset.mem_sym_iff.1 (Finset.mem_coe.1 hY)
    exact Sym.coe_injective (hB (X : Multiset ℕ) (Y : Multiset ℕ)
      (fun i hi => (mem_cut.1 (hX' i (Sym.mem_coe.1 hi))).2)
      (fun i hi => (mem_cut.1 (hY' i (Sym.mem_coe.1 hi))).2)
      X.2 Y.2 hXY)
  have hcard : ((cut A N).sym h).card ≤ h * N + 1 := by
    have h1 := Finset.card_le_card_of_injOn (sig (k := h)) hmaps hinj
    rwa [Finset.card_range] at h1
  exact (pow_le_factorial_mul_card_sym (cut A N) h).trans (Nat.mul_le_mul_left _ hcard)

theorem cnt_pow_le_partial (A : Set ℕ) (r n j L : ℕ) (hj : 1 ≤ j) (hL : j * n ≤ L) :
    cnt A (j * n) ^ (r + 1) ≤ (r + 1).factorial *
      (((cut A L).sym (r + 1)).filter (fun X => sig X / ((r + 1) * n + 1) < j)).card := by
  have hsub : (cut A (j * n)).sym (r + 1) ⊆
      ((cut A L).sym (r + 1)).filter (fun X => sig X / ((r + 1) * n + 1) < j) := by
    intro X hX
    rw [Finset.mem_filter]
    refine ⟨Finset.sym_mono (cut_mono A hL) _ hX, ?_⟩
    have h1 : sig X ≤ (r + 1) * (j * n) :=
      count_sig_le (fun a ha => (mem_cut.1 ha).1.2) hX
    rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]
    calc sig X ≤ (r + 1) * (j * n) := h1
      _ = j * ((r + 1) * n) := by ring
      _ < j * ((r + 1) * n) + j := Nat.lt_add_of_pos_right hj
      _ = j * ((r + 1) * n + 1) := by ring
  exact (pow_le_factorial_mul_card_sym (cut A (j * n)) (r + 1)).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))

theorem sum_card_fiber_eq {ι : Type*} (S : Finset ι) (φ : ι → ℕ) (j : ℕ) :
    ∑ i ∈ range j, (S.filter (fun X => φ X = i)).card = (S.filter (fun X => φ X < j)).card := by
  have H : Set.MapsTo φ (S.filter (fun X => φ X < j) : Finset ι) (range j : Finset ℕ) := by
    intro X hX
    exact Finset.mem_coe.2 (Finset.mem_range.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hX)).2)
  rw [Finset.card_eq_sum_card_fiberwise H]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < j := Finset.mem_range.1 hi
  congr 1
  ext X
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, lt_of_eq_of_lt h2 hi'⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩
    exact ⟨h1, h2⟩

theorem sum_card_fiber_sq_le {ι : Type*} (S : Finset ι) (φ : ι → ℕ) (u : ℕ) :
    ∑ i ∈ range u, (S.filter (fun X => φ X = i)).card ^ 2
      ≤ ((S ×ˢ S).filter (fun p => φ p.1 = φ p.2)).card := by
  have H : Set.MapsTo (fun p : ι × ι => φ p.1)
      (((S ×ˢ S).filter (fun p => φ p.1 = φ p.2)).filter (fun p => φ p.1 < u) : Finset (ι × ι))
      (range u : Finset ℕ) := by
    intro p hp
    exact Finset.mem_coe.2 (Finset.mem_range.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2)
  calc ∑ i ∈ range u, (S.filter (fun X => φ X = i)).card ^ 2
      ≤ ∑ i ∈ range u, ((((S ×ˢ S).filter (fun p => φ p.1 = φ p.2)).filter
          (fun p => φ p.1 < u)).filter (fun p => φ p.1 = i)).card := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i < u := Finset.mem_range.1 hi
        rw [sq, ← Finset.card_product]
        refine Finset.card_le_card fun p hp => ?_
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨⟨hp.1.1, hp.2.1⟩, hp.1.2.trans hp.2.2.symm⟩, lt_of_eq_of_lt hp.1.2 hi'⟩, hp.1.2⟩
    _ = (((S ×ˢ S).filter (fun p => φ p.1 = φ p.2)).filter (fun p => φ p.1 < u)).card :=
        (Finset.card_eq_sum_card_fiberwise H).symm
    _ ≤ ((S ×ˢ S).filter (fun p => φ p.1 = φ p.2)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)

end Erdos41Even
