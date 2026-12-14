import Erdos41Even.Count
import Erdos41Even.Energy
import Erdos41Even.Analytic

/-!
# Erdős #41 for even `h`: `B_{2k}` sets are thin

`Erdos41Even.erdos41_even`: for `k ≥ 1`, a set `A ⊆ ℕ` whose sums of `2k` elements determine the
summands has `liminf |A ∩ [1, N]| / N ^ (1 / (2k)) = 0`.

The theorem is due to Erdős (`k = 1`), Nash (`k = 2`) and Chen (Acta Arith. 64 (1993)) in general.
The argument follows Rackham and Šarka, Electron. J. Combin. 17 (2010), R35, Theorem 3.1 (`d = 1`),
reshaped. The `(r+1)`-multisets of `A ∩ [1, v n]` (`n = v ^ (2r+1)`, `k = r + 1`) are sorted into
blocks by `ΣX / ((r+1) n + 1)`. The squares of the block counts sum to `O(n)` (`energy_le`, the
only place besides the trivial bound `cnt_pow_le` where the hypothesis is used), their partial sums
are at least `A(j n) ^ (r+1) / (r+1)!` (`cnt_pow_le_partial`), and `harmonic_le_energy` turns a
lower bound `A(N) ^ (2k) ≥ δ N` into `δ H_v = O(1)`, which fails for large `v`.

Modules: `Defs` (`cut`, `cnt`, `sig`), `Count`, `Energy`, `Analytic`, and this one (`comb_bounds`,
`no_lower_density`, `erdos41_even`).
-/

namespace Erdos41Even

open Finset Filter

/-- The constant `C = h! (h + 1)`, `h = 2 (r + 1)`: `A(v ^ h) ≤ C v`. -/
def cOne (r : ℕ) : ℕ := (2 * (r + 1)).factorial * (2 * (r + 1) + 1)

/-- The constant in the energy bound `∑ c i ^ 2 ≤ K₂ n`. -/
def kTwo (r : ℕ) : ℕ := 2 * (r + 1) + 2 + cOne r * (cOne r + r) ^ (2 * r)

/-- The combinatorial input, in `ℕ`: block counts `c i` of the `(r+1)`-multisets of
`A ∩ [1, v n]`, `n = v ^ (2r+1)`, with partial sums bounded below and energy bounded above. -/
theorem comb_bounds {A : Set ℕ} {r : ℕ} (hB : Erdos41.NtupleCondition A (2 * (r + 1)))
    (v : ℕ) (hv : 1 ≤ v) :
    ∃ c : ℕ → ℕ,
      (∀ j, 1 ≤ j → j ≤ v →
        cnt A (j * v ^ (2 * r + 1)) ^ (r + 1) ≤ (r + 1).factorial * ∑ i ∈ range j, c i) ∧
      ∑ i ∈ range v, c i ^ 2 ≤ kTwo r * v ^ (2 * r + 1) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, n = v ^ (2 * r + 1) := ⟨_, rfl⟩
  rw [← hn]
  have hn1 : 1 ≤ n := hn ▸ Nat.one_le_pow _ _ hv
  have hW : 1 ≤ (r + 1) * n + 1 := Nat.le_add_left _ _
  refine ⟨fun i => (((cut A (v * n)).sym (r + 1)).filter
      (fun X => sig X / ((r + 1) * n + 1) = i)).card, ?_, ?_⟩
  · intro j hj1 hjv
    rw [sum_card_fiber_eq ((cut A (v * n)).sym (r + 1)) (fun X => sig X / ((r + 1) * n + 1)) j]
    exact cnt_pow_le_partial A r n j (v * n) hj1 (Nat.mul_le_mul_right n hjv)
  · have h7 := sum_card_fiber_sq_le ((cut A (v * n)).sym (r + 1))
      (fun X => sig X / ((r + 1) * n + 1)) v
    have h6 := energy_le hB (cut A (v * n)) (fun a ha => (mem_cut.1 ha).2) ((r + 1) * n + 1) hW
    have h3 := cnt_pow_le hB (v * n)
    have hLpow : v * n = v ^ (2 * (r + 1)) := by
      rw [hn]; ring
    have hc1 : 1 ≤ cOne r :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.succ_pos _)
    have hm : cnt A (v * n) ≤ cOne r * v := by
      have hvpow : 1 ≤ v ^ (2 * (r + 1)) := Nat.one_le_pow _ _ hv
      have hpow : cnt A (v * n) ^ (2 * (r + 1)) ≤ (cOne r * v) ^ (2 * (r + 1)) := by
        calc cnt A (v * n) ^ (2 * (r + 1))
            ≤ (2 * (r + 1)).factorial * (2 * (r + 1) * (v * n) + 1) := h3
          _ ≤ (2 * (r + 1)).factorial * ((2 * (r + 1) + 1) * v ^ (2 * (r + 1))) := by
              apply Nat.mul_le_mul_left
              rw [hLpow]
              have e : (2 * (r + 1) + 1) * v ^ (2 * (r + 1))
                  = 2 * (r + 1) * v ^ (2 * (r + 1)) + v ^ (2 * (r + 1)) := by ring
              rw [e]
              exact Nat.add_le_add_left hvpow _
          _ = cOne r * v ^ (2 * (r + 1)) := by rw [cOne, mul_assoc]
          _ ≤ cOne r ^ (2 * (r + 1)) * v ^ (2 * (r + 1)) :=
              Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
          _ = (cOne r * v) ^ (2 * (r + 1)) := (mul_pow _ _ _).symm
      exact (Nat.pow_le_pow_iff_left (by omega)).1 hpow
    have hsym : ((cut A (v * n)).sym r).card ≤ ((cOne r + r) * v) ^ r := by
      calc ((cut A (v * n)).sym r).card ≤ ((cut A (v * n)).card + r) ^ r := card_sym_le_pow _ _
        _ ≤ ((cOne r + r) * v) ^ r := by
            apply Nat.pow_le_pow_left
            have e : (cOne r + r) * v = cOne r * v + r * v := by ring
            have hrv : r ≤ r * v := Nat.le_mul_of_pos_right r hv
            have hm' : (cut A (v * n)).card ≤ cOne r * v := hm
            rw [e]
            exact Nat.add_le_add hm' hrv
    calc ∑ i ∈ range v, (((cut A (v * n)).sym (r + 1)).filter
          (fun X => sig X / ((r + 1) * n + 1) = i)).card ^ 2
        ≤ (((cut A (v * n)).sym (r + 1) ×ˢ (cut A (v * n)).sym (r + 1)).filter
            (fun p => sig p.1 / ((r + 1) * n + 1) = sig p.2 / ((r + 1) * n + 1))).card := h7
      _ ≤ 2 * ((r + 1) * n + 1) + (cut A (v * n)).card * ((cut A (v * n)).sym r).card ^ 2 := h6
      _ ≤ 2 * ((r + 1) * n + 1) + (cOne r * v) * (((cOne r + r) * v) ^ r) ^ 2 :=
          Nat.add_le_add_left (Nat.mul_le_mul hm (Nat.pow_le_pow_left hsym 2)) _
      _ = 2 * ((r + 1) * n + 1) + cOne r * (cOne r + r) ^ (2 * r) * n := by
          have e : (cOne r * v) * (((cOne r + r) * v) ^ r) ^ 2
              = cOne r * (cOne r + r) ^ (2 * r) * v ^ (2 * r + 1) := by
            rw [← pow_mul, mul_pow, mul_comm r 2, pow_succ]
            ring
          rw [hn, e]
      _ ≤ kTwo r * n := by
          have e : kTwo r * n
              = 2 * ((r + 1) * n) + 2 * n + cOne r * (cOne r + r) ^ (2 * r) * n := by
            rw [kTwo]; ring
          rw [e]
          omega

theorem no_lower_density {A : Set ℕ} {r : ℕ} (hB : Erdos41.NtupleCondition A (2 * (r + 1)))
    (δ : ℝ) (hδ : 0 < δ) (M₀ : ℕ)
    (h : ∀ N ≥ M₀, δ * N ≤ (cnt A N : ℝ) ^ (2 * (r + 1))) : False := by
  have hfac : (0 : ℝ) < ((r + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hbound : ∀ v : ℕ, max M₀ 1 ≤ v →
      ∑ i ∈ range v, (1 / ((i : ℝ) + 1)) ≤ 4 * ((r + 1).factorial : ℝ) ^ 2 * kTwo r / δ := by
    intro v hv
    have hv1 : 1 ≤ v := le_trans (le_max_right _ _) hv
    have hvM : M₀ ≤ v := le_trans (le_max_left _ _) hv
    obtain ⟨c, hc1, hc2⟩ := comb_bounds hB v hv1
    obtain ⟨n, hn⟩ : ∃ n, n = v ^ (2 * r + 1) := ⟨_, rfl⟩
    rw [← hn] at hc1 hc2
    have hn1 : 1 ≤ n := hn ▸ Nat.one_le_pow _ _ hv1
    have hvn : v ≤ n := by
      rw [hn]; exact Nat.le_self_pow (by omega) v
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hpart : ∀ j ≤ v, δ * n / ((r + 1).factorial : ℝ) ^ 2 * j
        ≤ (∑ i ∈ range j, (c i : ℝ)) ^ 2 := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp
      have hM : M₀ ≤ j * n := le_trans hvM (le_trans hvn (Nat.le_mul_of_pos_left n hjpos))
      have h5 := h (j * n) hM
      have h6 : (cnt A (j * n) : ℝ) ^ (r + 1)
          ≤ (r + 1).factorial * ∑ i ∈ range j, (c i : ℝ) := by
        exact_mod_cast hc1 j hjpos hj
      have h7 : (cnt A (j * n) : ℝ) ^ (2 * (r + 1))
          ≤ ((r + 1).factorial * ∑ i ∈ range j, (c i : ℝ)) ^ 2 := by
        rw [mul_comm 2 (r + 1), pow_mul]
        exact pow_le_pow_left₀ (by positivity) h6 2
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc δ * n * j = δ * ((j * n : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (cnt A (j * n) : ℝ) ^ (2 * (r + 1)) := h5
        _ ≤ ((r + 1).factorial * ∑ i ∈ range j, (c i : ℝ)) ^ 2 := h7
        _ = (∑ i ∈ range j, (c i : ℝ)) ^ 2 * ((r + 1).factorial : ℝ) ^ 2 := by ring
    have h8 := harmonic_le_energy (fun i => (c i : ℝ))
      (δ * n / ((r + 1).factorial : ℝ) ^ 2) v (by positivity) (fun i => Nat.cast_nonneg _) hpart
    have h9 : ∑ i ∈ range v, (c i : ℝ) ^ 2 ≤ kTwo r * n := by exact_mod_cast hc2
    have h10 : δ * n / ((r + 1).factorial : ℝ) ^ 2 / 4 * ∑ i ∈ range v, (1 / ((i : ℝ) + 1))
        ≤ kTwo r * n := h8.trans h9
    rw [le_div_iff₀ hδ]
    generalize (∑ i ∈ range v, (1 / ((i : ℝ) + 1))) = H at h10 ⊢
    rw [div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h10
    refine le_of_mul_le_mul_left ?_ hnpos
    have e1 : (n : ℝ) * (H * δ) = δ * n * H := by ring
    have e2 : (n : ℝ) * (4 * ((r + 1).factorial : ℝ) ^ 2 * kTwo r)
        = kTwo r * n * (((r + 1).factorial : ℝ) ^ 2 * 4) := by ring
    rw [e1, e2]
    exact h10
  have htend := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨v, hv1, hv2⟩ := ((htend.eventually_gt_atTop
    (4 * ((r + 1).factorial : ℝ) ^ 2 * kTwo r / δ)).and
      (eventually_ge_atTop (max M₀ 1))).exists
  have := hbound v hv2
  linarith

theorem erdos41_even : statement := by
  intro k hk A hB _
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  simp only [ncard_eq_cnt]
  refine liminf_eq_zero_of_frequently_lt _ (fun N => by positivity) fun ε hε => ?_
  by_contra hnf
  obtain ⟨M₀, hM₀⟩ := eventually_pow_ge (cnt A) (r + 1) hk ε hε hnf
  exact no_lower_density hB (ε ^ (2 * (r + 1))) (by positivity) M₀ hM₀

end Erdos41Even
