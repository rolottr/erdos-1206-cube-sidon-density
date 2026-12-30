import Mathlib

open Finset

namespace LocalCubes

def box (B : ℕ) := range B ×ˢ Icc 1 B

def grid (e B : ℕ) :=
  (box B).filter fun p => Nat.Coprime (e * (B + p.1) + 1) p.2

private def bad (e B d : ℕ) :=
  (box B).filter fun p => d ∣ e * (B + p.1) + 1 ∧ d ∣ p.2

private lemma first_le {e B d i j : ℕ} (hd : 0 < d)
    (hi : d ∣ e * (B + i) + 1) (hj : d ∣ e * (B + j) + 1)
    (heq : i / d = j / d) : i ≤ j := by
  by_contra! h
  have hc : Nat.Coprime d e := Nat.Coprime.of_dvd_left hi
    ((Nat.coprime_mul_left_add_left 1 e (B+i)).mpr (by simp))
  have hs := Nat.dvd_sub hi hj
  rw [Nat.add_sub_add_right, ← Nat.mul_sub, Nat.add_sub_add_left] at hs
  have hl := Nat.le_of_dvd (by omega : 0 < i-j) (hc.dvd_of_dvd_mul_left hs)
  have h1 := Nat.div_add_mod i d
  rw [heq] at h1
  have h2 := Nat.div_add_mod j d
  have h3 := Nat.mod_lt i hd
  omega

private lemma bad_bound {e B d : ℕ} (hd : 0 < d) (hb : d ≤ B) :
    (bad e B d).card * d^2 ≤ 2*B^2 := by
  have hcard : (bad e B d).card ≤ ((range (B/d+1)) ×ˢ Icc 1 (B/d)).card := by
    apply card_le_card_of_injOn (fun p => (p.1 / d, p.2 / d))
    · intro p hp
      simp only [bad, box, mem_coe, mem_filter, mem_product, mem_range, mem_Icc] at hp ⊢
      exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hp.1.1.le),
        (Nat.le_div_iff_mul_le hd).2 (by simpa using Nat.le_of_dvd hp.1.2.1 hp.2.2),
        Nat.div_le_div_right hp.1.2.2⟩
    · intro p hp q hq he
      simp only [bad, mem_coe, mem_filter, Prod.mk.injEq] at hp hq he
      exact Prod.ext (le_antisymm (first_le hd hp.2.1 hq.2.1 he.1)
        (first_le hd hq.2.1 hp.2.1 he.1.symm)) (by
          have ht := congrArg (· * d) he.2
          simpa only [Nat.div_mul_cancel hp.2.2, Nat.div_mul_cancel hq.2.2] using ht)
  simp only [card_product, card_range, Nat.card_Icc, Nat.add_sub_cancel] at hcard
  have hx := Nat.div_mul_le_self B d
  calc
    _ ≤ (B / d + 1) * (B / d) * d ^ 2 := Nat.mul_le_mul_right _ hcard
    _ = (B / d * d + d) * (B / d * d) := by ring
    _ ≤ (B + B) * B := Nat.mul_le_mul (Nat.add_le_add hx hb) hx
    _ = _ := by ring

private lemma tail_bound (e B : ℕ) :
    3 * (∑ i ∈ Ico 3 B, (bad e B (i+1)).card) ≤ 2*B^2 := by
  by_cases h : 3 ≤ B
  · have hh : (∑ i ∈ Ico 3 B, ((bad e B (i+1)).card : ℚ)) ≤
        ∑ i ∈ Ico 3 B, ((-(2*(B:ℚ)^2) / ((i:ℚ)+1)) - (-(2*(B:ℚ)^2) / i)) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hil, hir⟩ := mem_Ico.mp hi
      have hip : 0 < (i:ℚ) := by exact_mod_cast (show 0 < i by omega)
      have hd : (bad e B (i+1)).card * (i*(i+1)) ≤ 2*B^2 :=
        le_trans (Nat.mul_le_mul_left _ (show i*(i+1) ≤ (i+1)^2 by nlinarith))
          (bad_bound (by omega) hir)
      have hc : ((bad e B (i+1)).card : ℚ) * (i*(i+1:ℚ)) ≤ 2*(B:ℚ)^2 := by
        exact_mod_cast hd
      field_simp
      linarith
    have ht := sum_Ico_sub (fun i => -(2*(B:ℚ)^2)/(i:ℚ)) h
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at ht
    rw [ht] at hh
    have hn : -(2*(B:ℚ)^2) / B ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
    have hq : (3:ℚ) * (∑ i ∈ Ico 3 B, ((bad e B (i+1)).card : ℚ)) ≤ 2*(B:ℚ)^2 :=
      by linarith
    exact_mod_cast hq
  · simp [Ico_eq_empty_of_le (by omega : B ≤ 3)]

theorem grid_bound (e B : ℕ) (he : 6 ∣ e) : B^2 ≤ 3 * (grid e B).card := by
  let pred := fun p : ℕ × ℕ => Nat.Coprime (e * (B + p.1) + 1) p.2
  have hs : ((box B).filter fun p => ¬pred p) ⊆
      (Ico 3 B).biUnion (fun i => bad e B (i+1)) := by
    intro p hp
    obtain ⟨hp, hn⟩ := mem_filter.mp hp
    have hj := (mem_Icc.mp (mem_product.mp hp).2).1
    let d := (e * (B + p.1) + 1).gcd p.2
    have hd : d ∣ e * (B + p.1) + 1 := Nat.gcd_dvd_left _ _
    have hjd : d ∣ p.2 := Nat.gcd_dvd_right _ _
    have hb := Nat.le_of_dvd hj hjd
    have hn1 : d ≠ 1 := hn
    have hl : 4 ≤ d := by
      by_contra! hc
      have h0 : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
      have hk : d ∣ 6 := by interval_cases d <;> decide
      have hu := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (hk.trans he) (B+p.1))).2 hd
      exact hn1 (Nat.eq_one_of_dvd_one hu)
    refine mem_biUnion.mpr ⟨d-1, mem_Ico.mpr ⟨by omega, ?_⟩, ?_⟩
    · have hpb := (mem_Icc.mp (mem_product.mp hp).2).2
      omega
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
      exact mem_filter.mpr ⟨hp, hd, hjd⟩
  have hu := (card_le_card hs).trans card_biUnion_le
  have hl := (Nat.mul_le_mul_left 3 hu).trans (tail_bound e B)
  have hc := card_filter_add_card_filter_not (s := box B) pred
  have hbox : (box B).card = B^2 := by simp [box, sq]
  rw [hbox] at hc
  change B^2 ≤ 3 * ((box B).filter pred).card
  omega

end LocalCubes
