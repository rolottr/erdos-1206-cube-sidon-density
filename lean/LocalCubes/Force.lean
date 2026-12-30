import LocalCubes.Thin
import LocalCubes.Euler

open Finset Filter

namespace LocalCubes

private theorem remove_multiples {A : Set ℕ} (hA : 0 < lower A) :
    ∃ c : ℕ, ∀ p ≥ c, 0 < lower {x | x ∈ A ∧ ¬ p ∣ x} := by
  classical
  obtain ⟨c,hc,he⟩ := (lower_pos A).mp hA
  refine ⟨4*c,?_⟩
  intro p hp
  have hp0 : 0 < p := by omega
  let B := {x | x ∈ A ∧ ¬ p ∣ x}
  apply (lower_pos B).mpr
  refine ⟨2*c, by positivity, ?_⟩
  filter_upwards [he,eventually_ge_atTop p] with N hN hn
  let D := trunc A N \ trunc B N
  have hs : D ⊆ (range (N/p+1)).image (fun t => t*p) := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
    obtain ⟨hl,ha⟩ := mem_trunc.mp ha
    have hu : p ∣ x := by
      by_contra ht
      exact hb (mem_trunc.mpr ⟨hl,ha,ht⟩)
    exact mem_image.mpr ⟨x/p,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hl.le)),
      Nat.div_mul_cancel hu⟩
  have hh : D.card ≤ N/p+1 := by
    exact (card_le_card hs).trans (card_image_le.trans (card_range _).le)
  have hc' : 2*c*D.card ≤ N := by
    have he' : 2*c*D.card ≤ p*(N/p) := by
      have hl := Nat.div_pos hn hp0
      calc
        _ ≤ 2*c*(2*(N/p)) := Nat.mul_le_mul_left _ (by omega)
        _ = 4*c*(N/p) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hp
    exact he'.trans (Nat.mul_div_le _ _)
  have hbig : (trunc A N).card ≤ D.card + (trunc B N).card := card_le_card_sdiff_add_card
  linarith only [hN,hc',Nat.mul_le_mul_left c hbig]

theorem force_numerator {A : Set ℕ} (hA : 0 < lower A) :
    ∃ c : ℕ, ∀ p ≥ c, p.Prime → p % 3 = 2 →
    ∃ B ⊆ A, 0 < lower B ∧
    ∀ (z x y w t : ℕ), 0 < t → t*y ∈ B → t*w ∈ B →
      0 < z → z < x → x ≤ y → y < w → z^3+w^3 = x^3+y^3 →
    ∀ (U V H G n d : ℤ), EulerForm U V H G z x y w →
      H ≠ 0 → G ≠ 0 → G*d = n*H^2 → (p : ℤ) ∣ n := by
  obtain ⟨c,hc⟩ := remove_multiples hA
  refine ⟨max c 5,?_⟩
  intro p hp hpri hmod
  let _ : Fact p.Prime := ⟨hpri⟩
  obtain ⟨B,hb,hd,hs⟩ := thin_residue (hc p (by omega)) (by decide : 0 < 1) hpri.pos
  refine ⟨B,fun _ ha => (hb ha).1,hd,?_⟩
  intro z x y w t ht by' bw hz hzx hxy hyw he U V H G n d hf hH hG hnd
  have hn : w ≤ 2*y := by
    by_contra! h
    have h3 := Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)
    have hxy' := Nat.pow_le_pow_left hxy 3
    linarith only [he,h3,hxy',Nat.zero_le (z^3),Nat.zero_le (y^3)]
  have heq : t*y ≡ t*w [MOD p] := by
    rcases hs _ by' _ bw (Nat.mul_lt_mul_of_pos_left hyw ht) with ha | ha
    · exact ha.2
    · have hle := Nat.mul_le_mul_left t hn
      rw [mul_left_comm t 2] at hle
      omega
  have hw0 : ((t*w : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact (hb bw).2
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  apply top_pair (by omega : 5 ≤ p) hmod hf hH hG hnd
    (by exact_mod_cast he) (by omega) (t:=(t:ZMod p)) hw0
  · simpa only [Nat.cast_mul, Int.cast_natCast] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr heq
  · simp

end LocalCubes
