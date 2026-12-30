import Mathlib

open Finset Filter

namespace LocalCubes

noncomputable def trunc (A : Set ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (range n).filter (· ∈ A)

@[simp] lemma mem_trunc {A : Set ℕ} {n a : ℕ} : a ∈ trunc A n ↔ a < n ∧ a ∈ A := by
  classical
  simp [trunc]

noncomputable def lower (A : Set ℕ) :=
  atTop.liminf fun n : ℕ => (((A ∩ Set.Iio n).ncard : ℝ) / n)

lemma lower_eq (A : Set ℕ) :
    lower A = atTop.liminf fun n : ℕ => (((trunc A n).card : ℝ) / n) := by
  have he (n : ℕ) : A ∩ Set.Iio n = ↑(trunc A n) := by
    ext x
    simp [and_comm]
  simp only [lower,he,Set.ncard_coe_finset]

theorem lower_pos (A : Set ℕ) :
    0 < lower A ↔ ∃ c : ℕ, 0 < c ∧ ∀ᶠ n in atTop, n ≤ c * (trunc A n).card := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := exists_nat_one_div_lt h
    rw [lower_eq] at hc
    have hu : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => ((trunc A n).card : ℝ) / n) :=
      ⟨0, eventually_map.mpr (Eventually.of_forall fun _ => by dsimp; positivity)⟩
    refine ⟨c+1,by omega,?_⟩
    filter_upwards [eventually_lt_of_lt_liminf hc hu, eventually_gt_atTop 0] with n hn hn0
    have hlt := (div_lt_div_iff₀ (by positivity) (by positivity)).mp hn
    rw [one_mul,mul_comm] at hlt
    exact_mod_cast hlt.le
  · rintro ⟨c,hc,he⟩
    rw [lower_eq]
    have hb (n : ℕ) : ((trunc A n).card : ℝ) / n ≤ 1 := by
      apply div_le_one_of_le₀ _ (by positivity)
      exact_mod_cast (show (trunc A n).card ≤ n by
        classical
        simpa [trunc] using card_le_card (filter_subset (· ∈ A) (range n)))
    apply lt_of_lt_of_le (by positivity : 0 < (1:ℝ)/c)
    apply le_liminf_of_le (isCoboundedUnder_ge_of_le _ hb)
    filter_upwards [he,eventually_gt_atTop 0] with n hn hn0
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul,mul_comm]
    exact_mod_cast hn

def Separated (k : ℕ) (A : Set ℕ) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, p < q → k*q ≤ (k+1)*p ∨ (k+1)*p < q

private lemma band {k T U : ℕ} (hk : 0 < k) (hU : 0 < U)
    (s : Finset ℕ) (hs : 2*U ≤ s.card) (ht : ∀ a ∈ s, a < T*U) :
    ∃ b : Finset ℕ, b ⊆ s ∧ U ≤ k*T*b.card ∧ (∀ p ∈ b, U ≤ p) ∧
      ∀ p ∈ b, ∀ q ∈ b, k*q ≤ (k+1)*p := by
  let t := s \ range U
  have hcard : U ≤ t.card := by
    have hh := card_le_card_sdiff_add_card (s:=s) (t:=range U)
    rw [card_range] at hh
    unfold t
    omega
  let f := fun a => k*a/U
  have hf : ∀ a ∈ t, f a ∈ range (k*T) := by
    intro a ha
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hU).mpr
    rw [mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (ht a (mem_sdiff.mp ha).1) hk
  let b := fun u => t.filter fun a => f a = u
  have hex : ∃ u ∈ range (k*T), U ≤ k*T*(b u).card := by
    by_contra! h
    have he := sum_card_fiberwise_eq_card_filter t (range (k*T)) f
    rw [filter_true_of_mem hf] at he
    have he' : (∑ u ∈ range (k*T), (b u).card) = t.card := he
    have hT : 0 < T := by
      obtain ⟨a,ha⟩ := card_pos.mp (hU.trans_le hcard)
      have := ht a (mem_sdiff.mp ha).1
      by_contra! hn
      rw [show T = 0 by omega, zero_mul] at this
      omega
    have hi := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by positivity : k*T ≠ 0)) h
    rw [← Finset.mul_sum, he', sum_const,card_range,smul_eq_mul] at hi
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left _ hcard)) hi
  obtain ⟨u,_,hu⟩ := hex
  have hmin (p) (hp : p ∈ b u) : U ≤ p :=
    le_of_not_gt (fun h => (mem_sdiff.mp (mem_filter.mp hp).1).2 (mem_range.mpr h))
  refine ⟨b u, fun a ha => (mem_sdiff.mp (mem_filter.mp ha).1).1, hu,hmin,?_⟩
  intro p hp q hq
  have heq : k*q/U = k*p/U := (mem_filter.mp hq).2.trans (mem_filter.mp hp).2.symm
  have h1 := Nat.div_add_mod (k*q) U
  rw [heq] at h1
  have h2 := Nat.div_add_mod (k*p) U
  have h3 := Nat.mod_lt (k*q) hU
  have h4 := hmin p hp
  rw [add_mul,one_mul]
  omega

private lemma pick_residue {M : ℕ} (hm : 0 < M) (b : Finset ℕ) :
    ∃ c ⊆ b, b.card ≤ M*c.card ∧ ∀ x ∈ c, ∀ y ∈ c, x ≡ y [MOD M] := by
  let f := fun a => a % M
  let s := fun i => b.filter fun a => f a = i
  have hf : ∀ a ∈ b, f a ∈ range M := fun a _ => mem_range.mpr (Nat.mod_lt a hm)
  obtain ⟨i,hi,hmax⟩ := exists_max_image (range M) (fun u => (s u).card)
    (nonempty_range_iff.mpr hm.ne')
  have he := sum_card_fiberwise_eq_card_filter b (range M) f
  rw [filter_true_of_mem hf] at he
  refine ⟨s i,filter_subset _ _,?_,?_⟩
  · have hle : (∑ j ∈ range M, (s j).card) ≤ ∑ _j ∈ range M, (s i).card := sum_le_sum hmax
    change (∑ j ∈ range M, (s j).card) = b.card at he
    rw [he,sum_const,card_range,smul_eq_mul] at hle
    exact hle
  · intro x hx y hy
    exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

theorem thin_residue {A : Set ℕ} (hA : 0 < lower A) {k M : ℕ} (hk : 0 < k) (hm : 0 < M) :
    ∃ B ⊆ A, 0 < lower B ∧ ∀ p ∈ B, ∀ q ∈ B, p < q →
      (k*q ≤ (k+1)*p ∧ p ≡ q [MOD M]) ∨ (k+1)*p < q := by
  obtain ⟨c,hc,h⟩ := (lower_pos A).mp hA
  obtain ⟨n0,hn0⟩ := eventually_atTop.1 h
  let T := 2*c
  let H := T*(k+2)
  let U := fun i : ℕ => (n0+1)*H^i
  have ht : 0 < T := by unfold T; positivity
  have hh : 1 < H := by unfold H; nlinarith
  have hu (i : ℕ) : 0 < U i := by unfold U; positivity
  have hband (i : ℕ) : ∃ b : Finset ℕ,
      b ⊆ trunc A (T*U i) ∧ U i ≤ k*T*b.card ∧ (∀ p ∈ b, U i ≤ p) ∧
      ∀ p ∈ b, ∀ q ∈ b, k*q ≤ (k+1)*p := by
    refine band hk (hu i) _ ?_ (fun _ ha => (mem_trunc.mp ha).1)
    have hbound : n0 ≤ T*U i :=
      le_trans (Nat.le_succ n0) (le_trans
        (Nat.le_mul_of_pos_right _ (by positivity : 0 < H^i))
        (Nat.le_mul_of_pos_left _ ht))
    apply Nat.le_of_mul_le_mul_left _ hc
    rw [show c*(2*U i) = T*U i by unfold T;ring]
    exact hn0 _ hbound
  choose b₀ hb₀ hsize₀ hmin₀ hclose₀ using hband
  choose b hsub hcount hsame using fun i => pick_residue hm (b₀ i)
  have hb (i : ℕ) := (hsub i).trans (hb₀ i)
  have hsize (i : ℕ) : U i ≤ k*T*M*(b i).card := by
    rw [mul_assoc (k*T)]
    exact (hsize₀ i).trans (Nat.mul_le_mul_left _ (hcount i))
  let B : Set ℕ := {p | ∃ i, p ∈ b i}
  have hmax {p i} (hp : p ∈ b i) : p < T*U i := (mem_trunc.mp (hb i hp)).1
  have hjump {p q i j} (hp : p ∈ b i) (hq : q ∈ b j) (hij : i < j) : (k+1)*p < q := by
    calc
      _ < (k+2)*(T*U i) := by
        have := hmax hp
        exact Nat.mul_lt_mul_of_lt_of_le (by omega) this.le
          (by have := Nat.mul_pos ht (hu i); omega)
      _ = U (i+1) := by unfold U; rw [pow_succ]; unfold H; ring
      _ ≤ U j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hij)
      _ ≤ q := hmin₀ _ _ (hsub j hq)
  refine ⟨B, ?_, ?_, ?_⟩
  · rintro p ⟨i,hi⟩
    exact (mem_trunc.mp (hb i hi)).2
  · apply (lower_pos B).mpr
    refine ⟨T*H*(k*T*M), by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (T*(n0+1))] with N hN
    let i := Nat.log H (N/(T*(n0+1)))
    have hd : 0 < T*(n0+1) := by positivity
    have hl : T*U i ≤ N := by
      rw [show T*U i = H^i*(T*(n0+1)) by unfold U; ring]
      exact (Nat.le_div_iff_mul_le hd).mp
        (Nat.pow_log_le_self _ (Nat.div_pos hN hd).ne')
    have hr : N < T*H*U i := by
      rw [show T*H*U i = H^(i+1)*(T*(n0+1)) by unfold U; rw [pow_succ]; ring]
      exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_pow_succ_log_self hh _)
    have hs : b i ⊆ trunc B N := by
      intro p hp
      exact mem_trunc.mpr ⟨(hmax hp).trans_le hl, i, hp⟩
    rw [mul_assoc (T*H)]
    exact hr.le.trans (Nat.mul_le_mul_left _ ((hsize i).trans
      (Nat.mul_le_mul_left _ (card_le_card hs))))
  · rintro p ⟨i,hp⟩ q ⟨j,hq⟩ hpq
    rcases lt_trichotomy i j with hij | hij | hij
    · exact Or.inr (hjump hp hq hij)
    · subst j
      exact Or.inl ⟨hclose₀ i p (hsub i hp) q (hsub i hq), hsame i p hp q hq⟩
    · have hq' := hjump hq hp hij
      have := Nat.le_mul_of_pos_left q (by omega : 0 < k+1)
      omega

theorem thin {A : Set ℕ} (hA : 0 < lower A) {k : ℕ} (hk : 0 < k) :
    ∃ B ⊆ A, 0 < lower B ∧ Separated k B := by
  obtain ⟨B,hb,hp,hs⟩ := thin_residue hA hk (by decide : 0 < 1)
  exact ⟨B,hb,hp,fun p a q b h => (hs p a q b h).imp_left And.left⟩

def Endpoints (K z x y w : ℕ) : Prop :=
  (K*(x-z) < (K+1)*(w-y) ∨ K*(w-y) < x-z) ∧
  K*(y-z) < (K+1)*(w-x) ∧ K*(x+y) < (K+1)*(z+w)

private lemma factor_cubes {z x y w : ℕ} (hzx : z < x) (hyw : y < w)
    (he : z^3+w^3 = x^3+y^3) :
    (x-z)*(x^2+x*z+z^2) = (w-y)*(w^2+w*y+y^2) := by
  zify [hzx.le, hyw.le] at he ⊢
  linarith

private lemma close_first {K z x y w : ℕ} (hk : 0 < K) (hz : 0 < z)
    (hzx : z < x) (hyw : y < w) (he : z^3+w^3 = x^3+y^3)
    (hn : 4*K*w ≤ (4*K+1)*z) : K*(x-z) < (K+1)*(w-y) := by
  have hh : K*w^2 < (K+1)*z^2 := by
    have hs := Nat.pow_le_pow_left hn 2
    have hpos : 0 < (8*K-1)*z^2 := by
      exact Nat.mul_pos (by omega) (by positivity)
    rw [Nat.sub_mul,one_mul] at hpos
    have hx : z^2 < 8*K*z^2 := by omega
    apply Nat.lt_of_mul_lt_mul_left (a := 16*K)
    linarith only [hs,hx]
  have hb : K*(w^2+w*y+y^2) < (K+1)*(x^2+x*z+z^2) := by
    calc
      _ ≤ K*(w^2+w*w+w^2) := by gcongr
      _ < (K+1)*(z^2+z*z+z^2) := by linarith only [hh]
      _ ≤ _ := by gcongr
  apply Nat.lt_of_mul_lt_mul_right (a := x^2+x*z+z^2)
  rw [mul_assoc, factor_cubes hzx hyw he]
  simpa only [mul_assoc,mul_comm,mul_left_comm] using
    Nat.mul_lt_mul_of_pos_left hb (show 0 < w-y by omega)

private lemma far_first {K z x y w : ℕ} (hk : 0 < K) (hzx : z < x) (hyw : y < w)
    (he : z^3+w^3 = x^3+y^3) (hf : (4*K+1)*x < w) : K*(w-y) < x-z := by
  have hs : ((4*K+1)*x)^2 < w^2 := Nat.pow_lt_pow_left hf (by decide)
  have hb : K*(x^2+x*z+z^2) < w^2+w*y+y^2 := by
    calc
      _ ≤ K*(x^2+x*x+x^2) := by gcongr
      _ ≤ ((4*K+1)*x)^2 := by
        have h : 3*K ≤ (4*K+1)^2 := by nlinarith
        rw [mul_pow]
        linarith only [Nat.mul_le_mul_right (x^2) h]
      _ < _ := by omega
  apply Nat.lt_of_mul_lt_mul_right (a := x^2+x*z+z^2)
  rw [factor_cubes hzx hyw he]
  simpa only [mul_assoc,mul_comm,mul_left_comm] using
    Nat.mul_lt_mul_of_pos_left hb (show 0 < w-y by omega)

theorem endpoints {A : Set ℕ} {K z x y w : ℕ} (hk : 0 < K) (hA : Separated (4*K) A)
    (az : z ∈ A) (ax : x ∈ A) (aw : w ∈ A)
    (hz : 0 < z) (hzx : z < x) (hxy : x ≤ y) (hyw : y < w)
    (he : z^3+w^3 = x^3+y^3) : Endpoints K z x y w := by
  rcases hA z az w aw (by omega) with hn | hf
  · have h1 := close_first hk hz hzx hyw he hn
    refine ⟨Or.inl h1, ?_, ?_⟩
    · zify [show z ≤ y by omega, show x ≤ w by omega, hzx.le, hyw.le] at h1 ⊢
      linarith
    · zify [hzx.le,hyw.le] at h1 ⊢
      linarith
  have hx : (4*K+1)*x < w := by
    rcases hA x ax w aw (by omega) with h | h
    · have h4 : 4*w ≤ 5*x := by
        have hh := Nat.le_mul_of_pos_left (w-x) hk
        rw [Nat.mul_sub] at hh
        have hp : K*x ≤ K*w := Nat.mul_le_mul_left K (by omega)
        linarith only [h,hh,Nat.sub_add_cancel hp, Nat.sub_add_cancel (show x ≤ w by omega)]
      have h5 : 5*z < w := lt_of_le_of_lt (by gcongr;omega) hf
      have h6 : 4*z < x := by omega
      have hw3 := Nat.pow_le_pow_left h4 3
      have hz3 := Nat.pow_lt_pow_left h6 (by decide : 3 ≠ 0)
      have hxy3 := Nat.pow_le_pow_left hxy 3
      linarith only [he,hw3,hz3,hxy3,Nat.zero_le (x^3)]
    · exact h
  refine ⟨Or.inr (far_first hk hzx hyw he hx), ?_, ?_⟩
  · zify [show z ≤ y by omega, show x ≤ w by omega]
    have := Nat.mul_le_mul_left K hyw.le
    linarith [Nat.zero_le (K*z), Nat.zero_le (K*x)]
  · have := Nat.mul_le_mul_left K hyw.le
    linarith [Nat.zero_le (K*z), Nat.zero_le (K*x)]

theorem avoid_compact_ratios {A : Set ℕ} (hA : 0 < lower A) {K : ℕ} (hk : 0 < K) :
    ∃ B ⊆ A, 0 < lower B ∧ ∀ z ∈ B, ∀ x ∈ B, ∀ y ∈ B, ∀ w ∈ B,
      0 < z → z < x → x ≤ y → y < w → z^3+w^3 = x^3+y^3 → Endpoints K z x y w := by
  obtain ⟨B,hb,hp,hs⟩ := thin hA (by positivity : 0 < 4*K)
  exact ⟨B,hb,hp,fun _ az _ ax _ _ _ aw => endpoints hk hs az ax aw⟩

end LocalCubes
