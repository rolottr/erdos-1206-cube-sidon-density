import LocalCubes.Thin

open Finset Filter Topology

namespace LocalCubes

private lemma multiple_bound (w : ℕ → ℕ) (hw : ∀ i, 0 < w i)
    (hs : Summable fun i => (1:ℝ) / w i) (N : ℕ) (s : Finset ℕ)
    (he : ∀ x ∈ s, 0 < x ∧ x < N ∧ ∃ i, w i ∣ x) :
    (s.card : ℝ) ≤ N * ∑' i, (1:ℝ) / w i := by
  classical
  choose! f hf using (show ∀ x ∈ s, ∃ i, w i ∣ x from fun x hx => (he x hx).2.2)
  let T := s.image f
  let M := fun i => (Icc 1 (N/w i)).image (fun t => t*w i)
  have hc : s ⊆ T.biUnion M := by
    intro x hx
    have hu := hf x hx
    obtain ⟨hp,hl,_⟩ := he x hx
    refine mem_biUnion.mpr ⟨f x,mem_image_of_mem f hx,mem_image.mpr
      ⟨x/w (f x),mem_Icc.mpr ⟨?_,Nat.div_le_div_right hl.le⟩, Nat.div_mul_cancel hu⟩⟩
    exact Nat.div_pos (Nat.le_of_dvd hp hu) (hw _)
  have hcnt : s.card ≤ ∑ i ∈ T, (N/w i) := by
    apply ((card_le_card hc).trans card_biUnion_le).trans
    apply sum_le_sum
    intro i _
    exact card_image_le.trans (by simp)
  calc
    _ ≤ ((∑ i ∈ T, N/w i : ℕ) : ℝ) := by exact_mod_cast hcnt
    _ ≤ ∑ i ∈ T, (N:ℝ) * (1/w i) := by
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro i _
      rw [← mul_div_assoc,mul_one]
      have hp := hw i
      exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self N (w i))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum T (fun i _ => by positivity))
        (by positivity)

private lemma tail {A : Set ℕ} (hA : 0 < lower A) (w : ℕ → ℕ) (hw : ∀ i, 0 < w i)
    (hs : Summable fun i => (1:ℝ) / w i) :
    ∃ B ⊆ A, 0 < lower B ∧ ∃ L : ℕ, ∀ i ≥ L, ∀ x ∈ B, 0 < x → ¬ w i ∣ x := by
  classical
  obtain ⟨c,hc,h⟩ := (lower_pos A).mp hA
  obtain ⟨L,hL⟩ := ((tendsto_sum_nat_add (fun i => (1:ℝ) / w i)).eventually
    (gt_mem_nhds (by positivity : 0 < (1:ℝ)/(2*c)))).exists
  let B := {x | x ∈ A ∧ (0 < x → ∀ i, ¬w (i+L) ∣ x)}
  refine ⟨B,fun _ hx => hx.1,?_,L,?_⟩
  · apply (lower_pos B).mpr
    refine ⟨2*c, by positivity, ?_⟩
    filter_upwards [h] with N hN
    let s := trunc A N \ trunc B N
    have he : ∀ x ∈ s, 0 < x ∧ x < N ∧ ∃ i, w (i+L) ∣ x := by
      intro x hx
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
      obtain ⟨hl,ha⟩ := mem_trunc.mp ha
      have hh : ¬ (0 < x → ∀ i, ¬w (i+L) ∣ x) :=
        fun hx => hb (mem_trunc.mpr ⟨hl,ha,hx⟩)
      push Not at hh
      exact ⟨hh.1,hl,hh.2⟩
    have hcnt := multiple_bound (fun i => w (i+L)) (fun _ => hw _)
      ((summable_nat_add_iff L).mpr hs) N s he
    have hcost : (s.card : ℝ) ≤ (N:ℝ)/(2*c) := by
      rw [← mul_one_div]
      exact hcnt.trans (mul_le_mul_of_nonneg_left hL.le (by positivity))
    have hsmall : s.card*(2*c) ≤ N := by
      exact_mod_cast (le_div_iff₀ (by positivity)).mp hcost
    have hbig : (trunc A N).card ≤ s.card + (trunc B N).card := card_le_card_sdiff_add_card
    linarith only [hN,hsmall,Nat.mul_le_mul_left c hbig]
  · intro i hi x hx hpos
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [add_comm]
    exact hx.2 hpos k

theorem avoid_summable {A : Set ℕ} (hA : 0 < lower A) (z w : ℕ → ℕ)
    (hz : ∀ i, 0 < z i) (hw : ∀ i, z i < w i) (hs : Summable fun i => (1:ℝ) / w i) :
    ∃ B ⊆ A, 0 < lower B ∧ ∀ i t : ℕ, 0 < t → t*z i ∈ B → t*w i ∉ B := by
  obtain ⟨U,hu,hp,L,hL⟩ := tail hA w (fun i => (hz i).trans (hw i)) hs
  let k := (range L).sup w + 1
  obtain ⟨B,hb,hbpos,hsep⟩ := thin hp (show 0 < k by unfold k; omega)
  refine ⟨B,hb.trans hu,hbpos,?_⟩
  intro i t ht htz htw
  by_cases hi : L ≤ i
  · exact hL i hi _ (hb htw) (Nat.mul_pos ht ((hz i).trans (hw i))) (dvd_mul_left _ _)
  have hle : w i ≤ k := (le_sup (f:=w) (mem_range.mpr (by omega : i < L))).trans
    (Nat.le_succ _)
  rcases hsep _ htz _ htw (Nat.mul_lt_mul_of_pos_left (hw i) ht) with hn | hf
  · have hh := Nat.mul_le_mul_left k (show z i + 1 ≤ w i from hw i)
    have hc : k*w i ≤ (k+1)*z i :=
      Nat.le_of_mul_le_mul_left (by simpa only [mul_left_comm,mul_comm,mul_assoc] using hn) ht
    linarith [hw i]
  · have hh : w i ≤ (k+1)*z i := hle.trans ((Nat.le_succ _).trans
      (Nat.le_mul_of_pos_right _ (hz i)))
    have hbound : t*w i ≤ (k+1)*(t*z i) := by
      simpa only [mul_left_comm,mul_comm,mul_assoc] using Nat.mul_le_mul_left t hh
    exact (not_lt_of_ge hbound) hf

theorem thin_with_exceptions {A : Set ℕ} (hA : 0 < lower A) (z w : ℕ → ℕ)
    (hz : ∀ i, 0 < z i) (hw : ∀ i, z i < w i) (hs : Summable fun i => (1:ℝ) / w i)
    {K : ℕ} (hk : 0 < K) :
    ∃ B ⊆ A, 0 < lower B ∧ (∀ i t : ℕ, 0 < t → t*z i ∈ B → t*w i ∉ B) ∧
      ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B,
      0 < a → a < b → b ≤ c → c < d → a^3+d^3 = b^3+c^3 → Endpoints K a b c d := by
  obtain ⟨U,hu,hd,hpair⟩ := avoid_summable hA z w hz hw hs
  obtain ⟨B,hb,hp,hend⟩ := avoid_compact_ratios hd hk
  exact ⟨B,hb.trans hu,hp,fun i t ht ha hb' => hpair i t ht (hb ha) (hb hb'),hend⟩

end LocalCubes
