import LocalCubes.Thin

open Finset Filter Topology

namespace LocalCubes

def SidonImage (A : Set ℕ) : Prop :=
  let S := (fun n : ℕ => n^3) '' A
  ∀ i₁ ∈ S, ∀ j₁ ∈ S, ∀ i₂ ∈ S, ∀ j₂ ∈ S,
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

namespace Orbit

variable {Q N M : ℕ} {S : Finset ℕ}

def Rough (Q N : ℕ) := (Icc 1 N).filter (fun r => r.Coprime Q)

def Smooth (Q : ℕ) (S : Finset ℕ) : Prop :=
  ∀ s ∈ S, 0 < s ∧ ∃ k : ℕ, s ∣ Q^k

private lemma recover {r s t : ℕ} (hr : r.Coprime Q) (hs : ∃ k : ℕ, s ∣ Q^k)
    (h : s ∣ r*t) : s ∣ t := by
  obtain ⟨k,hk⟩ := hs
  exact ((hr.pow_right k).of_dvd_right hk).symm.dvd_of_dvd_mul_left h

theorem disjoint_sum (hS : Smooth Q S) (N : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ r ∈ Rough Q N, ∑ s ∈ S, if r*s ≤ N then f (r*s) else 0) ≤
    ∑ n ∈ Icc 1 N, f n := by
  let T := ((Rough Q N) ×ˢ S).filter fun p => p.1*p.2 ≤ N
  let g := fun p : ℕ × ℕ => p.1*p.2
  have hs : T.image g ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨⟨r,s⟩,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨hp,hu⟩ := mem_filter.mp hp
    obtain ⟨hr,hs⟩ := mem_product.mp hp
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp (mem_filter.mp hr).1).1 (hS s hs).1,hu⟩
  have hi : Set.InjOn g ↑T := by
    rintro ⟨r,s⟩ hp ⟨a,t⟩ hq (he : r*s = a*t)
    obtain ⟨hr,hs⟩ := mem_product.mp (mem_filter.mp hp).1
    obtain ⟨ha,ht⟩ := mem_product.mp (mem_filter.mp hq).1
    have est : s = t := Nat.dvd_antisymm
      (recover (mem_filter.mp ha).2 (hS s hs).2 (he ▸ dvd_mul_left s r))
      (recover (mem_filter.mp hr).2 (hS t ht).2 (he.symm ▸ dvd_mul_left t a))
    subst t
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right (hS s hs).1 he) rfl
  have hh := sum_le_sum_of_subset_of_nonneg (f:=f) hs (fun i _ _ => hf i)
  rw [sum_image hi] at hh
  simpa only [T,sum_filter,sum_product,g] using hh

private lemma blocks (hQ : 1 < Q) (hM : 0 < M) (N : ℕ)
    (f : ℕ → ℝ) (hn : ∀ r, 0 ≤ f r) (ha : ∀ r t, 0 < r → r ≤ t → f t ≤ f r) :
    (Q.totient : ℝ) * (∑ k ∈ range (N/(Q*M)), f ((k+1)*Q)) ≤
      ∑ r ∈ Rough Q N, if r*M ≤ N then f r else 0 := by
  let V := (range Q).filter (Q.Coprime ·)
  let T := range (N/(Q*M)) ×ˢ V
  let g := fun p : ℕ × ℕ => p.2+p.1*Q
  let W := (Rough Q N).filter (fun r => r*M ≤ N)
  have hqp : 0 < Q := by omega
  have prop (k i : ℕ) (hk : k ∈ range (N/(Q*M))) (hi : i ∈ V) :
      0 < i+k*Q ∧ i+k*Q ≤ (k+1)*Q ∧ i+k*Q ∈ W := by
    obtain ⟨hl,hu⟩ := mem_filter.mp hi
    have hp : 0 < i := by
      by_contra! h
      have hh := hu.symm
      rw [show i = 0 by omega, Nat.coprime_zero_left] at hh
      omega
    have hlo := mem_range.mp hl
    have h1 : i+k*Q ≤ (k+1)*Q := by rw [add_mul,one_mul]; omega
    have h2 : (i+k*Q)*M ≤ N := by
      apply (Nat.mul_le_mul_right M h1).trans
      rw [mul_assoc]
      exact (Nat.le_div_iff_mul_le (Nat.mul_pos hqp hM)).mp (mem_range.mp hk)
    refine ⟨by omega,h1,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,?_⟩,
      (Nat.coprime_add_mul_right_left _ _ _).mpr hu.symm⟩,h2⟩⟩
    exact (Nat.le_mul_of_pos_right _ hM).trans h2
  have hi : Set.InjOn g ↑T := by
    rintro ⟨k,i⟩ hp ⟨l,j⟩ hq (he : i+k*Q = j+l*Q)
    have hi := mem_range.mp (mem_filter.mp (mem_product.mp hp).2).1
    have hj := mem_range.mp (mem_filter.mp (mem_product.mp hq).2).1
    have hij := congrArg (· % Q) he
    rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at hij
    change i = j at hij
    subst j
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right hqp (Nat.add_left_cancel he)) rfl
  have hs : T.image g ⊆ W := by
    intro n hn'
    obtain ⟨⟨k,i⟩,hki,rfl⟩ := mem_image.mp hn'
    obtain ⟨hk,hi'⟩ := mem_product.mp hki
    exact (prop k i hk hi').2.2
  have h := sum_le_sum_of_subset_of_nonneg (f:=f) hs (fun r _ _ => hn r)
  rw [sum_image hi] at h
  unfold T at h
  rw [sum_product] at h
  rw [← sum_filter]
  apply le_trans _ h
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  calc
    _ = ∑ _i ∈ V, f ((k+1)*Q) := by simp [V,Nat.totient_eq_card_coprime]
    _ ≤ _ := sum_le_sum fun i hi' => ha _ _ (prop k i hk hi').1 (prop k i hk hi').2.1

theorem packing {ι : Type*} (I : Finset ι) (V : Finset ℕ)
    (B : ι → ℕ → ℝ) (y b : ι → ℝ) (z w : ℕ → ℝ) (D : ℝ)
    (hD : 0 < D) (hy : ∀ i ∈ I, 0 ≤ y i) (hz : ∀ s ∈ V, 0 ≤ z s)
    (he : ∀ i ∈ I, b i ≤ ∑ s ∈ V, B i s * z s)
    (hc : ∀ s ∈ V, (∑ i ∈ I, y i * B i s) ≤ D * w s) :
    (∑ i ∈ I, y i*b i)/D ≤ ∑ s ∈ V, w s*z s := by
  rw [div_le_iff₀ hD, mul_comm, mul_sum]
  calc
    _ ≤ ∑ i ∈ I, ∑ s ∈ V, y i * B i s * z s := by
      apply sum_le_sum
      intro i hi
      simpa only [mul_sum,mul_assoc] using mul_le_mul_of_nonneg_left (he i hi) (hy i hi)
    _ = ∑ s ∈ V, (∑ i ∈ I, y i * B i s)*z s := by rw [sum_comm]; simp only [sum_mul]
    _ ≤ _ := sum_le_sum fun s hs => by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hc s hs) (hz s hs)

private lemma rough_count (hQ : 1 < Q) (hc : 0 < M) (N : ℕ) :
    (Q.totient : ℝ) * ((N:ℝ)/(Q*M)-1) ≤
    ∑ r ∈ Rough Q N, if r*M ≤ N then (1:ℝ) else 0 := by
  have h := blocks hQ hc N (fun _ => 1) (fun _ => zero_le_one) (fun _ _ _ _ => le_rfl)
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at h
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp : 0 < Q*M := Nat.mul_pos (by omega) hc
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity : 0 < (Q:ℝ)*M), mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ N hp).le

theorem jump_sum (hQ : 1 < Q) (hS : Smooth Q S) (N : ℕ)
    (J : Finset ℕ) (d : ℕ → ℝ) (z : ℕ → ℝ)
    (hj : ∀ c ∈ J, 0 < c ∧ 0 ≤ d c)
    (hz : ∀ n, 0 ≤ z n)
    (hrow : ∀ r ∈ Rough Q N, (∑ c ∈ J, if r*c ≤ N then d c else 0) ≤
      ∑ s ∈ S, if r*s ≤ N then z (r*s) else 0) :
    (Q.totient : ℝ) / Q * (∑ c ∈ J, d c / c) * N -
      (Q.totient : ℝ) * (∑ c ∈ J, d c) ≤ ∑ n ∈ Icc 1 N, z n := by
  apply le_trans _ (disjoint_sum hS N z hz)
  apply le_trans _ (sum_le_sum hrow)
  rw [sum_comm, mul_sum, sum_mul, mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro c hc
  obtain ⟨hp,hd⟩ := hj c hc
  have h := mul_le_mul_of_nonneg_right (rough_count hQ hp N) hd
  rw [sum_mul] at h
  convert h using 1
  · ring_nf
  · apply sum_congr rfl
    intro r _
    split <;> simp

private lemma limit_bound {f g : ℕ → ℝ} {a b : ℝ}
    (hg : Tendsto g atTop atTop) (hf : ∀ᶠ n in atTop, 0 ≤ f n)
    (h : ∀ᶠ n in atTop, f n ≤ a * g n + b) :
    limsup (fun n => f n / g n) atTop ≤ a := by
  have hlim : Tendsto (fun n => a + b/g n) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x:=a)).add ((tendsto_const_nhds (x:=b)).div_atTop hg)
  have low : IsBoundedUnder (· ≥ ·) atTop (fun n => f n / g n) := by
    refine ⟨0,eventually_map.mpr ?_⟩
    filter_upwards [hf,hg.eventually (eventually_gt_atTop 0)] with n hn hp
    exact div_nonneg hn hp.le
  apply le_trans _ hlim.limsup_eq.le
  apply limsup_le_limsup _ low.isCoboundedUnder_le hlim.isBoundedUnder_le
  filter_upwards [h,hg.eventually (eventually_gt_atTop 0)] with n hn hp
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  exact hn

theorem jump_limsup (hQ : 1 < Q) (hS : Smooth Q S)
    (J : Finset ℕ) (d : ℕ → ℝ) (z : ℕ → ℕ → ℝ)
    (hj : ∀ c ∈ J, 0 < c ∧ 0 ≤ d c)
    (hz : ∀ N n, z N n ∈ Set.Icc (0:ℝ) 1)
    (hrow : ∀ N, ∀ r ∈ Rough Q N, (∑ c ∈ J, if r*c ≤ N then d c else 0) ≤
      ∑ s ∈ S, if r*s ≤ N then z N (r*s) else 0) :
    limsup (fun N : ℕ => (∑ n ∈ Icc 1 N, (1-z N n)) / N) atTop ≤
      1 - (Q.totient : ℝ) / Q * (∑ c ∈ J, d c / c) := by
  apply limit_bound (b:=(Q.totient:ℝ)*(∑ c ∈ J, d c)) tendsto_natCast_atTop_atTop
  · exact Eventually.of_forall fun N => sum_nonneg fun n _ => sub_nonneg.mpr (hz N n).2
  refine Eventually.of_forall fun N => ?_
  have h := jump_sum hQ hS N J d (z N) hj (fun n => (hz N n).1) (hrow N)
  simp only [sum_sub_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one]
  linarith only [h]

private lemma rough_log (hQ : 1 < Q) (hM : 0 < M) (hN : 0 < N) :
    (Q.totient : ℝ) / Q * (Real.log N - Real.log ((Q:ℝ)*M)) ≤
    ∑ r ∈ Rough Q N, if r*M ≤ N then (r:ℝ)⁻¹ else 0 := by
  have hp : 0 < Q := by omega
  have h := blocks hQ hM N (fun r => (r:ℝ)⁻¹) (fun r => by positivity)
    (fun r t hr hrt => by
      simpa only [one_div] using one_div_le_one_div_of_le
        (by exact_mod_cast hr : 0 < (r:ℝ)) (by exact_mod_cast hrt : (r:ℝ) ≤ t))
  have hlog := log_le_harmonic_floor ((N:ℝ)/(↑(Q*M) : ℝ)) (by positivity)
  rw [Nat.floor_div_eq_div, Real.log_div (by positivity) (by positivity),Nat.cast_mul] at hlog
  apply le_trans (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (Q.totient:ℝ)/Q))
  apply le_trans _ h
  simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Nat.cast_mul]
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  exact le_of_eq (by ring)

theorem log_sum (hQ : 1 < Q) (hS : Smooth Q S) (hM : 0 < M)
    (hb : ∀ s ∈ S, s ≤ M) (hN : 0 < N)
    (L : ℝ) (hL : 0 ≤ L) (z : ℕ → ℝ) (hz : ∀ n, 0 ≤ z n)
    (hrow : ∀ r ∈ Rough Q N, L ≤ ∑ s ∈ S, z (r*s)/s) :
    (Q.totient : ℝ) / Q * L * (Real.log N - Real.log ((Q:ℝ)*M)) ≤
      ∑ n ∈ Icc 1 N, z n / n := by
  apply le_trans _ (disjoint_sum hS N (fun n => z n / n)
    (fun n => div_nonneg (hz n) (by positivity)))
  rw [mul_right_comm]
  apply le_trans (mul_le_mul_of_nonneg_right (rough_log hQ hM hN) hL)
  rw [sum_mul]
  apply sum_le_sum
  intro r hr
  by_cases h : r*M ≤ N
  · simp only [h, ↓reduceIte]
    rw [sum_ite_of_true (fun s hs => (Nat.mul_le_mul_left r (hb s hs)).trans h)]
    apply le_trans (mul_le_mul_of_nonneg_left (hrow r hr) (by positivity : 0 ≤ (r:ℝ)⁻¹))
    rw [mul_sum]
    apply sum_le_sum
    intro s _
    rw [Nat.cast_mul]
    exact le_of_eq (by ring)
  · simp only [h, ↓reduceIte,zero_mul]
    apply sum_nonneg
    intro s _
    split
    · exact div_nonneg (hz _) (by positivity)
    · exact le_rfl

theorem log_limsup (hQ : 1 < Q) (hS : Smooth Q S) (hM : 0 < M)
    (hb : ∀ s ∈ S, s ≤ M)
    (L : ℝ) (hL : 0 ≤ L) (z : ℕ → ℝ) (hz : ∀ n, z n ∈ Set.Icc (0:ℝ) 1)
    (hrow : ∀ r : ℕ, 0 < r → r.Coprime Q → L ≤ ∑ s ∈ S, z (r*s)/s) :
    limsup (fun N : ℕ => (∑ n ∈ Icc 1 N, (1-z n)/n) / Real.log N) atTop ≤
      1 - (Q.totient : ℝ) / Q * L := by
  apply limit_bound (b:=1 + (Q.totient:ℝ)/Q * L * Real.log ((Q:ℝ)*M))
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  · exact Eventually.of_forall fun N => sum_nonneg fun n _ =>
      div_nonneg (sub_nonneg.mpr (hz n).2) (by positivity)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h := log_sum hQ hS hM hb hN L hL z (fun n => (hz n).1)
    (fun r hr => hrow r (mem_Icc.mp (mem_filter.mp hr).1).1 (mem_filter.mp hr).2)
  have he := harmonic_le_one_add_log N
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at he
  simp only [sub_div,one_div,sum_sub_distrib,Function.comp_apply]
  linarith only [he,h]


noncomputable def omitRoot (A : Set ℕ) (n : ℕ) : ℝ := by
  classical
  exact if n ∈ A then 0 else 1

lemma omit_mem (A : Set ℕ) (n : ℕ) : omitRoot A n ∈ Set.Icc (0:ℝ) 1 := by
  classical
  unfold omitRoot
  split <;> simp

theorem clique {A : Set ℕ} (hA : SidonImage A) {r : ℕ} (hr : 0 < r)
    {ι : Type*} (I : Finset ι) (a b : ι → ℕ)
    (ha : Set.InjOn a ↑I) (hb : Set.InjOn b ↑I)
    (hd : Disjoint (I.image a) (I.image b))
    (he : ∀ i ∈ I, ∀ j ∈ I, a i^3 + b i^3 = a j^3 + b j^3) :
    (I.card:ℝ) - 1 ≤ ∑ s ∈ I.image a ∪ I.image b, omitRoot A (r*s) := by
  classical
  let T := I.filter fun i => r*a i ∈ A ∧ r*b i ∈ A
  have ht : T.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,hia,hib⟩ := mem_filter.mp hi
    obtain ⟨hj,hja,hjb⟩ := mem_filter.mp hj
    have eq : (r*a i)^3 + (r*b i)^3 = (r*a j)^3 + (r*b j)^3 := by
      simp only [mul_pow,← mul_add,he i hi j hj]
    rcases hA _ ⟨_,hia,rfl⟩ _ ⟨_,hja,rfl⟩ _ ⟨_,hib,rfl⟩ _ ⟨_,hjb,rfl⟩ eq with h | h
    · exact ha hi hj (Nat.eq_of_mul_eq_mul_left hr (Nat.pow_left_injective (by decide : 3 ≠ 0) h.1))
    · have h' := Nat.eq_of_mul_eq_mul_left hr (Nat.pow_left_injective (by decide : 3 ≠ 0) h.1)
      exact (Finset.disjoint_left.mp hd (mem_image_of_mem a hi) (h'.symm ▸ mem_image_of_mem b hj)).elim
  rw [sum_union hd,sum_image ha,sum_image hb,← sum_add_distrib]
  calc
    _ ≤ (I.card:ℝ) - (T.card:ℝ) := sub_le_sub_left (by exact_mod_cast ht) _
    _ = ∑ i ∈ I, ((1:ℝ) - if r*a i ∈ A ∧ r*b i ∈ A then 1 else 0) := by
      rw [sum_sub_distrib,← sum_filter]
      simp [T]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      unfold omitRoot
      by_cases h : r*a i ∈ A <;> by_cases k : r*b i ∈ A <;> simp [h,k]

theorem rounded_row (z : ℕ → ℝ) (hz : ∀ n, 0 ≤ z n)
    (hz' : ∀ n, z n = 0 ∨ z n = 1) (r N : ℕ) (V : Finset ℕ)
    (hV : V ⊆ S) (hle : ∀ s ∈ V, r*s ≤ N)
    (L : ℝ) (hL : L ≤ ∑ s ∈ V, z (r*s)) :
    (⌈L⌉₊:ℝ) ≤ ∑ s ∈ S, if r*s ≤ N then z (r*s) else 0 := by
  let W := V.filter (fun s => z (r*s) = 1)
  have he : (∑ s ∈ V, z (r*s)) = (W.card:ℝ) := by
    calc
      _ = ∑ s ∈ V, if z (r*s) = 1 then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro s _
        rcases hz' (r*s) with h | h <;> simp [h]
      _ = _ := by rw [← sum_filter]; simp [W]
  have hw : ⌈L⌉₊ ≤ W.card := Nat.ceil_le.mpr (hL.trans_eq he)
  rw [← sum_filter]
  have hs : V ⊆ S.filter (fun s => r*s ≤ N) := fun s h => mem_filter.mpr ⟨hV h,hle s h⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun s => z (r*s)) hs (fun s _ _ => hz _))
  rw [he]
  exact_mod_cast hw


private lemma abel (a : ℕ → ℝ) (c : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, c * n ≤ (∑ i ∈ Icc 1 n, a i) + 1) :
    ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
      c * (harmonic n : ℝ) ≤ (∑ i ∈ Icc 1 n, a i / i) + B := by
  let P (n : ℕ) := (∑ i ∈ Icc 1 n, a i) + 1 - c * n
  let L (n : ℕ) := ∑ i ∈ Icc 1 n, a i / i
  obtain ⟨m,hm⟩ := eventually_atTop.mp (h.and (eventually_gt_atTop 0))
  let B := c * (harmonic m : ℝ) + P m / m - L m
  have aux (n : ℕ) (hn : m ≤ n) :
      c * (harmonic n : ℝ) + P n / n ≤ L n + B := by
    induction n, hn using Nat.le_induction with
    | base => unfold B; linarith
    | succ n hn ih =>
      have hp : 0 ≤ P n := sub_nonneg.mpr (hm n hn).1
      have hn' : 0 < (n:ℝ) := by exact_mod_cast (hm n hn).2
      have hd : P n / ((n:ℝ)+1) ≤ P n / n :=
        div_le_div_of_nonneg_left hp hn' (by linarith)
      have he : P (n+1) = P n + a (n+1) - c := by
        unfold P
        rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),Nat.cast_add,Nat.cast_one]
        ring
      have hl : L (n+1) = L n + a (n+1) / ((n:ℝ)+1) := by
        unfold L
        rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),Nat.cast_add,Nat.cast_one]
      rw [he,hl,harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,Nat.cast_one]
      simp only [div_eq_mul_inv] at hd ih ⊢
      linarith only [hd,ih]
  refine ⟨B,?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  have hp : 0 ≤ P n := sub_nonneg.mpr (hm n hn).1
  exact le_trans (le_add_of_nonneg_right (div_nonneg hp (by positivity))) (aux n hn)

private lemma prefix_bound (A : Set ℕ) (n : ℕ) :
    ((trunc A n).card : ℝ) ≤ (∑ i ∈ Icc 1 n, (1-omitRoot A i)) + 1 := by
  classical
  have hs : trunc A n ⊆ insert 0 ((Icc 1 n).filter (· ∈ A)) := by
    intro i hi
    obtain ⟨hl,ha⟩ := mem_trunc.mp hi
    by_cases h : i = 0
    · simp [h]
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hl.le⟩,ha⟩)
  have he : ∀ i, 1-omitRoot A i = if i ∈ A then (1:ℝ) else 0 := by
    intro i
    unfold omitRoot
    split <;> simp
  simp_rw [he]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_le_card hs).trans (card_insert_le _ _)

theorem log_lower (hQ : 1 < Q) (hS : Smooth Q S) (hM : 0 < M)
    (hb : ∀ s ∈ S, s ≤ M) (L : ℝ) (hL : 0 ≤ L) (A : Set ℕ)
    (hrow : ∀ r : ℕ, 0 < r → r.Coprime Q → L ≤ ∑ s ∈ S, omitRoot A (r*s)/s) :
    lower A ≤ 1 - (Q.totient : ℝ) / Q * L := by
  let R := (Q.totient : ℝ) / Q * L
  have hR : 0 ≤ R := by unfold R; positivity
  by_contra! h
  obtain ⟨c,hc,hc'⟩ := exists_between h
  rw [lower_eq] at hc'
  have hu : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => ((trunc A n).card : ℝ) / n) :=
    ⟨0,eventually_map.mpr (Eventually.of_forall fun _ => by dsimp; positivity)⟩
  obtain ⟨B,hB⟩ := abel (fun n => 1 - omitRoot A n) c (by
    filter_upwards [eventually_lt_of_lt_liminf hc' hu,eventually_gt_atTop 0] with n hn hp
    exact ((lt_div_iff₀ (by positivity : 0 < (n:ℝ))).mp hn).le.trans (prefix_bound A n))
  have gap : 0 < c-(1-R) := sub_pos.mpr hc
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n,hn,hp,hg⟩ := (hB.and ((eventually_gt_atTop 0).and
    (ht.eventually (eventually_gt_atTop ((B+R*(1+Real.log ((Q:ℝ)*M)))/(c-(1-R))))))).exists
  have h1 := log_sum hQ hS hM hb hp L hL (omitRoot A) (fun n => (omit_mem A n).1)
    (fun r hr => hrow r (mem_Icc.mp (mem_filter.mp hr).1).1 (mem_filter.mp hr).2)
  have h2 := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) hR
  have h3 := log_le_harmonic_floor (n:ℝ) (by positivity)
  rw [Nat.floor_natCast] at h3
  have h4 := (div_lt_iff₀ gap).mp (lt_of_lt_of_le hg h3)
  have he : (∑ i ∈ Icc 1 n, (1 - omitRoot A i)/i) =
      (harmonic n:ℝ) - ∑ i ∈ Icc 1 n, omitRoot A i/i := by
    simp only [sub_div,one_div,sum_sub_distrib,harmonic_eq_sum_Icc,Rat.cast_sum,
      Rat.cast_inv,Rat.cast_natCast]
  rw [he] at hn
  change R * _ ≤ _ at h1
  linarith only [h1,h2,h4,hn]


structure Row (V : Finset ℕ) where
  I : Finset ℕ
  a : ℕ → ℕ
  b : ℕ → ℕ
  ha : Set.InjOn a ↑I
  hb : Set.InjOn b ↑I
  hd : Disjoint (I.image a) (I.image b)
  he : ∀ i ∈ I, ∀ j ∈ I, a i^3 + b i^3 = a j^3 + b j^3
  hv : I.image a ∪ I.image b ⊆ V

def Row.coeff {V : Finset ℕ} (e : Row V) (s : ℕ) : ℝ :=
  if s ∈ e.I.image e.a ∪ e.I.image e.b then 1 else 0

def Packed (V : Finset ℕ) (w : ℕ → ℝ) (L : ℝ) : Prop :=
  ∃ (I : Finset ℕ) (e : ℕ → Row V) (y : ℕ → ℝ) (D : ℝ),
    0 < D ∧ (∀ i ∈ I, 0 ≤ y i) ∧
    (∀ s ∈ V, (∑ i ∈ I, y i * (e i).coeff s) ≤ D * w s) ∧
    L ≤ (∑ i ∈ I, y i * (((e i).I.card:ℝ)-1))/D

theorem packed_row {V : Finset ℕ} {w : ℕ → ℝ} {L : ℝ} (p : Packed V w L)
    {A : Set ℕ} (hA : SidonImage A) {r : ℕ} (hr : 0 < r) :
    L ≤ ∑ s ∈ V, w s * omitRoot A (r*s) := by
  obtain ⟨I,e,y,D,hD,hy,hc,hl⟩ := p
  apply hl.trans
  apply packing I V (fun i => (e i).coeff) y (fun i => ((e i).I.card:ℝ)-1)
    (fun s => omitRoot A (r*s)) w D hD hy (fun s _ => (omit_mem A _).1) _ hc
  intro i _
  have h := clique hA hr (e i).I (e i).a (e i).b (e i).ha (e i).hb (e i).hd (e i).he
  have he : V.filter (fun s => s ∈ (e i).I.image (e i).a ∪ (e i).I.image (e i).b) =
      (e i).I.image (e i).a ∪ (e i).I.image (e i).b := by
    ext s
    exact mem_filter.trans (and_iff_right_of_imp (fun hs => (e i).hv hs))
  simp only [Row.coeff,ite_mul,one_mul,zero_mul,← sum_filter,he]
  exact h

def JumpTable (S J : Finset ℕ) (d : ℕ → ℝ) : Prop :=
  (∀ c ∈ J, 0 < c ∧ 0 ≤ d c) ∧
  ∀ c ∈ J, ∃ V ⊆ S, (∀ s ∈ V, s ≤ c) ∧
    ∃ L : ℝ, Packed V (fun _ => 1) L ∧
    (∑ i ∈ J, if i ≤ c then d i else 0) ≤ (⌈L⌉₊:ℝ)

theorem jump_table_row {J : Finset ℕ} {d : ℕ → ℝ} (p : JumpTable S J d)
    {A : Set ℕ} (hA : SidonImage A) {r : ℕ} (hr : 0 < r) (N : ℕ) :
    (∑ i ∈ J, if r*i ≤ N then d i else 0) ≤
      ∑ s ∈ S, if r*s ≤ N then omitRoot A (r*s) else 0 := by
  let T := J.filter (fun i => r*i ≤ N)
  by_cases ht : T.Nonempty
  · let c := T.max' ht
    obtain ⟨hc,hle⟩ := mem_filter.mp (T.max'_mem ht)
    obtain ⟨V,hV,hv,L,pk,hl⟩ := p.2 c hc
    have hz (n : ℕ) : omitRoot A n = 0 ∨ omitRoot A n = 1 := by
      unfold omitRoot
      split <;> simp
    have hv' (s : ℕ) (hs : s ∈ V) : r*s ≤ N := (Nat.mul_le_mul_left r (hv s hs)).trans hle
    have hpk : L ≤ ∑ s ∈ V, omitRoot A (r*s) := by simpa using packed_row pk hA hr
    apply le_trans _ (hl.trans (rounded_row (omitRoot A) (fun n => (omit_mem A n).1) hz r N V
      hV hv' L hpk))
    apply le_of_eq
    apply sum_congr rfl
    intro i hi
    have he : r*i ≤ N ↔ i ≤ c :=
      ⟨fun h => le_max' T i (mem_filter.mpr ⟨hi,h⟩), fun h => (Nat.mul_le_mul_left r h).trans hle⟩
    simp only [he]
  · rw [← sum_filter,show J.filter (fun i => r*i ≤ N) = ∅ from not_nonempty_iff_eq_empty.mp ht,
        sum_empty]
    apply sum_nonneg
    intro s _
    split
    · exact (omit_mem A _).1
    · exact le_rfl

def factors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311]

def modulus : ℕ := factors.prod

private def distinctFactors : List ℕ → Bool
  | [] => true
  | p :: t => decide p.Prime && (decide (p.Coprime t.prod) && distinctFactors t)

private lemma totient_list (L : List ℕ) (h : distinctFactors L) :
    L.prod.totient = (L.map (fun p => p-1)).prod := by
  induction L with
  | nil => simp
  | cons p t ih =>
    simp only [distinctFactors,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [List.prod_cons,List.map_cons,Nat.totient_mul h.2.1,Nat.totient_prime h.1,ih h.2.2]

set_option maxRecDepth 8192 in
private lemma factors_ok : distinctFactors factors := by
  decide +kernel

theorem modulus_totient : modulus.totient = 18894576250014090020863943581620556079667892082588256716100179611643638244498862386508118725317655684710400000000000000000000 := by
  rw [modulus, totient_list factors factors_ok]
  decide


private theorem modulus_eq : modulus = 195133959955058134502488637025552252876537200920889365778484014616008832503770745901542489344429915739687480227261852231729170 := by
  decide

private lemma modulus_gt : 1 < modulus := by
  rw [modulus_eq]
  decide

theorem harmonic_certificate (hS : Smooth modulus S) (hb : ∀ s ∈ S, s ≤ 350000)
    (pk : Packed S (fun s => (s:ℝ)⁻¹) (1633743800/1000477296))
    {A : Set ℕ} (hA : SidonImage A) :
    lower A ≤ 841882109/1000000000 ∧
    limsup (fun N : ℕ => (∑ n ∈ Icc 1 N, (1-omitRoot A n)/n) / Real.log N) atTop ≤
      841882109/1000000000 := by
  have hr (r : ℕ) (hp : 0 < r) (_ : r.Coprime modulus) :
      1633743800 / 1000477296 ≤ ∑ s ∈ S, omitRoot A (r*s)/s := by
    simpa only [div_eq_mul_inv,mul_comm] using packed_row pk hA hp
  have hc : 1 - (modulus.totient:ℝ) / modulus * (1633743800/1000477296) ≤
      841882109/1000000000 := by
    rw [modulus_totient,modulus_eq]
    norm_num
  exact ⟨(log_lower modulus_gt hS (by decide : 0 < 350000) hb _ (by norm_num) A hr).trans hc,
    (log_limsup modulus_gt hS (by decide : 0 < 350000) hb _ (by norm_num) (omitRoot A)
      (omit_mem A) hr).trans hc⟩

theorem finite_certificate (hS : Smooth modulus S) (J : Finset ℕ) (d : ℕ → ℝ)
    (p : JumpTable S J d)
    (hc : 438677648271731583673423625186294918807 / (2:ℝ)^128 ≤ ∑ i ∈ J, d i / i)
    (A : ℕ → Set ℕ) (hA : ∀ N, SidonImage (A N)) :
    limsup (fun N : ℕ => (∑ n ∈ Icc 1 N, (1-omitRoot (A N) n)) / N) atTop ≤
      875172475/1000000000 := by
  have h := jump_limsup modulus_gt hS J d (fun N => omitRoot (A N)) p.1
    (fun N => omit_mem (A N))
    (fun N _ hr => jump_table_row p (hA N) (mem_Icc.mp (mem_filter.mp hr).1).1 N)
  apply h.trans
  apply le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hc
    (by positivity : 0 ≤ (modulus.totient:ℝ)/modulus)) 1)
  rw [modulus_totient,modulus_eq]
  norm_num

theorem envelope_certificate (hS : Smooth modulus S) (J : Finset ℕ) (d : ℕ → ℝ)
    (p : JumpTable S J d)
    (hc : 438776216717047687528183135694264680416 / (2:ℝ)^128 ≤ ∑ i ∈ J, d i / i)
    (A : ℕ → Set ℕ) (hA : ∀ N, SidonImage (A N)) :
    limsup (fun N : ℕ => (∑ n ∈ Icc 1 N, (1-omitRoot (A N) n)) / N) atTop ≤
      875144426857/1000000000000 := by
  have h := jump_limsup modulus_gt hS J d (fun N => omitRoot (A N)) p.1
    (fun N => omit_mem (A N))
    (fun N _ hr => jump_table_row p (hA N) (mem_Icc.mp (mem_filter.mp hr).1).1 N)
  apply h.trans
  apply le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hc
    (by positivity : 0 ≤ (modulus.totient:ℝ)/modulus)) 1)
  rw [modulus_totient,modulus_eq]
  norm_num

end Orbit
end LocalCubes
