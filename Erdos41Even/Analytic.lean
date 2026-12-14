import Mathlib

/-!
# Erdős #41 for even `h`: the analytic lemmas

* `abel_core`: if the partial sums of `c` dominate those of a nonnegative antitone `w`, then
  `∑ w i ^ 2 ≤ ∑ c i ^ 2` (summation by parts, done as one induction).
* `harmonic_le_energy`: partial sums `≥ √(b j)` force `∑ c i ^ 2 ≥ (b / 4) H_u`.
* `liminf_eq_zero_of_frequently_lt`, `eventually_pow_ge`: the `liminf` wrapper and the passage from
  `N ^ (1 / (2k))` to natural powers.
-/

namespace Erdos41Even

open Finset Filter

theorem abel_core (c w : ℕ → ℝ) (u : ℕ) (hw0 : ∀ i, 0 ≤ w i) (hanti : ∀ i, w (i + 1) ≤ w i)
    (hD : ∀ j ≤ u, ∑ i ∈ range j, w i ≤ ∑ i ∈ range j, c i) :
    ∑ i ∈ range u, w i ^ 2 ≤ ∑ i ∈ range u, c i ^ 2 := by
  have key : ∀ j ≤ u, (∑ i ∈ range j, c i - ∑ i ∈ range j, w i) * w j
      ≤ ∑ i ∈ range j, (c i - w i) * w i := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hD (j + 1) hj
      have e1 : ∑ i ∈ range (j + 1), c i = ∑ i ∈ range j, c i + c j := sum_range_succ _ _
      have e2 : ∑ i ∈ range (j + 1), w i = ∑ i ∈ range j, w i + w j := sum_range_succ _ _
      have e3 : ∑ i ∈ range (j + 1), (c i - w i) * w i
          = ∑ i ∈ range j, (c i - w i) * w i + (c j - w j) * w j := sum_range_succ _ _
      have h3 : 0 ≤ ∑ i ∈ range (j + 1), c i - ∑ i ∈ range (j + 1), w i := by linarith
      have h4 : (∑ i ∈ range (j + 1), c i - ∑ i ∈ range (j + 1), w i) * w (j + 1)
          ≤ (∑ i ∈ range (j + 1), c i - ∑ i ∈ range (j + 1), w i) * w j :=
        mul_le_mul_of_nonneg_left (hanti j) h3
      calc (∑ i ∈ range (j + 1), c i - ∑ i ∈ range (j + 1), w i) * w (j + 1)
          ≤ (∑ i ∈ range (j + 1), c i - ∑ i ∈ range (j + 1), w i) * w j := h4
        _ = (∑ i ∈ range j, c i - ∑ i ∈ range j, w i) * w j + (c j - w j) * w j := by
            rw [e1, e2]; ring
        _ ≤ ∑ i ∈ range j, (c i - w i) * w i + (c j - w j) * w j := by linarith
        _ = ∑ i ∈ range (j + 1), (c i - w i) * w i := e3.symm
  have h5 := key u le_rfl
  have h6 : 0 ≤ (∑ i ∈ range u, c i - ∑ i ∈ range u, w i) * w u :=
    mul_nonneg (by linarith [hD u le_rfl]) (hw0 u)
  have h7 : 0 ≤ ∑ i ∈ range u, (c i - w i) * w i := h6.trans h5
  have h8 : 0 ≤ ∑ i ∈ range u, (c i ^ 2 - w i ^ 2 - 2 * ((c i - w i) * w i)) := by
    refine sum_nonneg fun i _ => ?_
    have e : c i ^ 2 - w i ^ 2 - 2 * ((c i - w i) * w i) = (c i - w i) ^ 2 := by ring
    rw [e]
    positivity
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum] at h8
  linarith

theorem harmonic_le_energy (c : ℕ → ℝ) (b : ℝ) (u : ℕ) (hb : 0 ≤ b) (hc : ∀ i, 0 ≤ c i)
    (hS : ∀ j ≤ u, b * j ≤ (∑ i ∈ range j, c i) ^ 2) :
    b / 4 * ∑ i ∈ range u, (1 / ((i : ℝ) + 1)) ≤ ∑ i ∈ range u, c i ^ 2 := by
  -- `s i = √i`, `d i = √(i+1) + √i`, `w i = √b (√(i+1) - √i) = √b / d i`
  have hs0 : ∀ i : ℕ, 0 ≤ √(i : ℝ) := fun i => Real.sqrt_nonneg _
  have hssq : ∀ i : ℕ, √(i : ℝ) ^ 2 = i := fun i => Real.sq_sqrt (Nat.cast_nonneg i)
  have hsmono : ∀ i : ℕ, √(i : ℝ) ≤ √((i + 1 : ℕ) : ℝ) := fun i =>
    Real.sqrt_le_sqrt (by push_cast; linarith)
  have hspos : ∀ i : ℕ, 0 < √((i + 1 : ℕ) : ℝ) := fun i =>
    Real.sqrt_pos.2 (by push_cast; positivity)
  have hdpos : ∀ i : ℕ, 0 < √((i + 1 : ℕ) : ℝ) + √(i : ℝ) := fun i =>
    add_pos_of_pos_of_nonneg (hspos i) (hs0 i)
  have hdmono : ∀ i : ℕ, √((i + 1 : ℕ) : ℝ) + √(i : ℝ)
      ≤ √((i + 1 + 1 : ℕ) : ℝ) + √((i + 1 : ℕ) : ℝ) := fun i =>
    add_le_add (hsmono (i + 1)) (hsmono i)
  have hid : ∀ i : ℕ, √((i + 1 : ℕ) : ℝ) - √(i : ℝ)
      = 1 / (√((i + 1 : ℕ) : ℝ) + √(i : ℝ)) := by
    intro i
    rw [eq_div_iff (hdpos i).ne']
    have h1 := hssq (i + 1)
    have h2 := hssq i
    push_cast at h1
    have e : (√((i + 1 : ℕ) : ℝ) - √(i : ℝ)) * (√((i + 1 : ℕ) : ℝ) + √(i : ℝ))
        = √((i + 1 : ℕ) : ℝ) ^ 2 - √(i : ℝ) ^ 2 := by ring
    rw [e, h2]
    push_cast
    linarith
  have hsb : 0 ≤ √b := Real.sqrt_nonneg b
  have hwsum : ∀ j : ℕ, ∑ i ∈ range j, √b * (√((i + 1 : ℕ) : ℝ) - √(i : ℝ)) = √b * √(j : ℝ) := by
    intro j
    rw [← mul_sum]
    congr 1
    have h := Finset.sum_range_sub (fun i : ℕ => √(i : ℝ)) j
    simpa using h
  have hmain := abel_core c (fun i => √b * (√((i + 1 : ℕ) : ℝ) - √(i : ℝ))) u
    (fun i => mul_nonneg hsb (sub_nonneg.2 (hsmono i)))
    (fun i => by
      show √b * (√((i + 1 + 1 : ℕ) : ℝ) - √((i + 1 : ℕ) : ℝ))
        ≤ √b * (√((i + 1 : ℕ) : ℝ) - √(i : ℝ))
      rw [hid (i + 1), hid i]
      exact mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (hdpos i) (hdmono i)) hsb)
    (fun j hj => by
      rw [hwsum j, ← Real.sqrt_mul hb]
      exact (Real.sqrt_le_left (sum_nonneg fun i _ => hc i)).2 (hS j hj))
  refine le_trans ?_ hmain
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  show b / 4 * (1 / ((i : ℝ) + 1)) ≤ (√b * (√((i + 1 : ℕ) : ℝ) - √(i : ℝ))) ^ 2
  rw [hid i, mul_pow, Real.sq_sqrt hb, div_pow, one_pow]
  have hd2 : (√((i + 1 : ℕ) : ℝ) + √(i : ℝ)) ^ 2 ≤ 4 * ((i : ℝ) + 1) := by
    have h1 := hssq (i + 1)
    push_cast at h1
    have h2 : √((i + 1 : ℕ) : ℝ) + √(i : ℝ) ≤ 2 * √((i + 1 : ℕ) : ℝ) := by linarith [hsmono i]
    calc (√((i + 1 : ℕ) : ℝ) + √(i : ℝ)) ^ 2 ≤ (2 * √((i + 1 : ℕ) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (hdpos i).le h2 2
      _ = 4 * ((i : ℝ) + 1) := by rw [mul_pow]; push_cast at h1 ⊢; rw [h1]; norm_num
  have hpos : (0 : ℝ) < (√((i + 1 : ℕ) : ℝ) + √(i : ℝ)) ^ 2 := by
    have := hdpos i
    positivity
  have h3 : 1 / (4 * ((i : ℝ) + 1)) ≤ 1 / (√((i + 1 : ℕ) : ℝ) + √(i : ℝ)) ^ 2 :=
    one_div_le_one_div_of_le hpos hd2
  calc b / 4 * (1 / ((i : ℝ) + 1)) = b * (1 / (4 * ((i : ℝ) + 1))) := by
        have : (i : ℝ) + 1 ≠ 0 := by positivity
        field_simp
    _ ≤ b * (1 / (√((i + 1 : ℕ) : ℝ) + √(i : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left h3 hb

theorem liminf_eq_zero_of_frequently_lt (f : ℕ → ℝ) (h0 : ∀ N, 0 ≤ f N)
    (hf : ∀ ε > 0, ∃ᶠ N in atTop, f N < ε) : liminf f atTop = 0 := by
  have hbelow : IsBoundedUnder (· ≥ ·) atTop f := isBoundedUnder_of ⟨0, h0⟩
  have hcob : IsCoboundedUnder (· ≥ ·) atTop f :=
    IsCoboundedUnder.of_frequently_le (a := 1) ((hf 1 one_pos).mono fun _ h => h.le)
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    exact liminf_le_of_frequently_le ((hf ε hε).mono fun _ h => h.le) hbelow
  · exact le_liminf_of_le hcob (Eventually.of_forall h0)

theorem eventually_pow_ge (a : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε)
    (h : ¬ ∃ᶠ N in atTop, (a N : ℝ) / (N : ℝ) ^ (1 / (2 * k : ℝ)) < ε) :
    ∃ M₀ : ℕ, ∀ N ≥ M₀, ε ^ (2 * k) * N ≤ (a N : ℝ) ^ (2 * k) := by
  rw [not_frequently] at h
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  refine ⟨max M 1, fun N hN => ?_⟩
  have hNM : M ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have h1 := hM N hNM
  rw [not_lt] at h1
  have hxpos : 0 < (N : ℝ) ^ (1 / (2 * k : ℝ)) := Real.rpow_pos_of_pos hNpos _
  have h2 : ε * (N : ℝ) ^ (1 / (2 * k : ℝ)) ≤ a N := (le_div_iff₀ hxpos).1 h1
  have hxk : ((N : ℝ) ^ (1 / (2 * k : ℝ))) ^ (2 * k) = N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have e : (1 / (2 * k : ℝ)) * ((2 * k : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp
    rw [e, Real.rpow_one]
  calc ε ^ (2 * k) * N = (ε * (N : ℝ) ^ (1 / (2 * k : ℝ))) ^ (2 * k) := by rw [mul_pow, hxk]
    _ ≤ (a N : ℝ) ^ (2 * k) := pow_le_pow_left₀ (by positivity) h2 _

end Erdos41Even
