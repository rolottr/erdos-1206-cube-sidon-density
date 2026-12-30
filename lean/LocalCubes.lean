import LocalCubes.Force
import LocalCubes.Orbit
import LocalCubes.Tail
import LocalCubes.Form
import LocalCubes.Grid

open Finset

namespace LocalCubes

variable {m r h N n : ℕ}

def factor (m r N z k : ℕ) := m*(N/(m*z)+k+1)+r

private lemma factor_pos (hm : 0 < m) (r N z k : ℕ) : 0 < factor m r N z k := by
  unfold factor
  positivity

private lemma fit {z w k M : ℕ} (hm : 0 < m) (hr : r < m) (hz : 0 < z)
    (hw : 2*h*w ≤ (2*h+1)*z) (hk : k < M) (hN : 4*h*m*M*w ≤ N) :
    N < factor m r N z k * z ∧ h*(factor m r N z k * w) ≤ (h+1)*N := by
  let a := N/(m*z)
  have hc : m*z*a ≤ N := Nat.mul_div_le _ _
  have hu : N < m*z*(a+1) := by
    have hmz := Nat.mod_lt N (Nat.mul_pos hm hz)
    have he := Nat.div_add_mod N (m*z)
    rw [mul_add,mul_one]
    unfold a
    omega
  change N < (m*(a+k+1)+r)*z ∧ h*((m*(a+k+1)+r)*w) ≤ (h+1)*N
  constructor
  · apply lt_of_lt_of_le hu
    rw [mul_right_comm m z]
    gcongr
    nlinarith
  · have hlo := Nat.mul_le_mul_left (m*a) hw
    have hhi := Nat.mul_le_mul_left (2*h+1) hc
    have hv : m*(k+1)+r ≤ 2*m*M := by
      have := Nat.mul_le_mul_left m (show k+1 ≤ M by omega)
      have := Nat.le_mul_of_pos_right m (show 0 < M by omega)
      rw [mul_assoc]
      omega
    have hrest := Nat.mul_le_mul_left (2*h*w) hv
    linarith only [hlo,hhi,hrest,hN]

abbrev Key := (Σ _ : ℕ, (ℕ × ℕ) × ℕ)

namespace Params

variable (P : Params m h)

def keys (n : ℕ) : Finset Key :=
  (range (n+1)).sigma fun a => grid P.e (2^a) ×ˢ range (4^(n-a))

def out (r N i j k : ℕ) : Quad :=
  let f := P.edge i j
  scale (factor m r N f.z k) f

def encode (r N : ℕ) (s : Key) := P.out r N (2^s.1+s.2.1.1) s.2.1.2 s.2.2

private lemma place {i j k M B : ℕ} (hr : r < m)
    (hj : 0 < j) (ji : j ≤ i) (hi : i < 2*B) (hk : k < M) (hN : P.C*M*B^2 ≤ N) :
    Collision m r h N (P.out r N i j k) := by
  let f := P.edge i j
  let t := factor m r N f.z k
  have hf : P.Valid i j f := P.valid hj ji
  have ht : 0 < t := factor_pos P.hm _ _ _ _
  have hq : P.q i ≤ (2*P.e+1)*B := by
    have := Nat.mul_le_mul_left P.e hi.le
    have hb : 1 ≤ B := by omega
    unfold q
    linarith
  have hheight : f.w ≤ P.D*B^2 := by
    apply hf.height.trans
    unfold D
    rw [mul_assoc, ← mul_pow]
    gcongr
  have hbound : 4*h*m*M*f.w ≤ N := by
    apply le_trans (Nat.mul_le_mul_left _ hheight)
    rwa [show 4*h*m*M*(P.D*B^2) = P.C*M*B^2 by unfold C; ring]
  obtain ⟨hl,hu⟩ := fit P.hm hr hf.pos hf.width hk hbound
  have htr : t ≡ r [MOD m] := by
    unfold t factor
    simp [Nat.ModEq, Nat.add_mod]
  have res {x : ℕ} (hx : x ≡ 1 [MOD m]) : t*x ≡ r [MOD m] := by
    simpa using htr.mul hx
  change Collision m r h N (scale t f)
  refine ⟨hl, Nat.mul_lt_mul_of_pos_left hf.zx ht, Nat.mul_lt_mul_of_pos_left hf.xy ht,
    Nat.mul_lt_mul_of_pos_left hf.yw ht,hu,res hf.rz,res hf.rx,res hf.ry,res hf.rw1,?_⟩
  simp only [scale,mul_pow,← mul_add,hf.cubes]

private lemma count_keys : (n+1)*4^n ≤ 3*(P.keys n).card := by
  rw [keys,card_sigma,Finset.mul_sum]
  calc
    _ = ∑ _a ∈ range (n+1), 4^n := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro a ha
      rw [card_product,card_range,← mul_assoc]
      have h := grid_bound P.e (2^a) P.e6
      have hal : a ≤ n := Nat.le_of_lt_succ (mem_range.mp ha)
      have he : (2^a)^2 * 4^(n-a) = 4^n := by
        rw [← pow_mul, mul_comm a, pow_mul, show (2:ℕ)^2 = 4 by decide, ← pow_add,
          Nat.add_sub_of_le hal]
      exact he ▸ Nat.mul_le_mul_right (4^(n-a)) h

private lemma dyadic {a a' i i' : ℕ} (hi : i < 2^a)
    (he : 2^a+i = 2^a'+i') : a' ≤ a := by
  by_contra! h
  have hh : (2:ℕ)^(a+1) ≤ 2^a' := Nat.pow_le_pow_right (by decide) h
  rw [pow_succ] at hh
  omega

private lemma injective (r N n : ℕ) : Set.InjOn (P.encode r N) ↑(P.keys n) := by
  rintro ⟨a,⟨i,j⟩,k⟩ ha ⟨a',⟨i',j'⟩,k'⟩ ha' he
  simp only [keys, grid, box, mem_coe, mem_sigma, mem_product, mem_filter, mem_range, mem_Icc] at ha ha'
  obtain ⟨_,⟨⟨hi,hj,hjb⟩,hc⟩,_⟩ := ha
  obtain ⟨_,⟨⟨hi',hj',hjb'⟩,hc'⟩,_⟩ := ha'
  have hf := P.valid hj (show j ≤ 2^a+i by omega)
  have hf' := P.valid hj' (show j' ≤ 2^a'+i' by omega)
  simp only [encode,out] at he
  obtain ⟨hii,hjj,htt⟩ := P.unique (factor_pos P.hm _ _ _ _) hc hc' hf hf' he
  have haa := le_antisymm (dyadic hi' hii.symm) (dyadic hi hii)
  subst a'
  have := Nat.add_left_cancel hii
  subst i'
  subst j'
  unfold factor at htt
  have hk := Nat.eq_of_mul_eq_mul_left P.hm (Nat.add_right_cancel htt)
  have : k = k' := by omega
  subst k'
  rfl

theorem many (hr : r < m) (hN : P.C*4^n ≤ N) :
    ∃ S : Finset Quad, (n+1)*4^n ≤ 3*S.card ∧ ∀ f ∈ S, Collision m r h N f := by
  refine ⟨(P.keys n).image (P.encode r N), ?_, ?_⟩
  · rw [card_image_of_injOn (P.injective r N n)]
    exact P.count_keys
  · intro f hf
    obtain ⟨⟨a,⟨i,j⟩,k⟩,ha,rfl⟩ := mem_image.mp hf
    simp only [keys, grid, box, mem_sigma, mem_product, mem_filter, mem_range, mem_Icc] at ha
    obtain ⟨ha,⟨⟨hi,hj,hjb⟩,_⟩,hk⟩ := ha
    have hb : P.C*4^(n-a)*(2^a)^2 ≤ N := by
      rw [mul_assoc, ← pow_mul, mul_comm a, pow_mul, show (2:ℕ)^2 = 4 by decide, ← pow_add,
        Nat.sub_add_cancel (by omega : a ≤ n)]
      exact hN
    exact P.place hr hj (show j ≤ 2^a+i by omega) (show 2^a+i < 2*2^a by omega) hk hb

end Params

theorem local_collisions (m h : ℕ) (hm : 0 < m) (hh : 0 < h) :
    ∃ C : ℕ, 0 < C ∧ ∀ r < m, ∀ N ≥ C, ∃ S : Finset Quad,
      (Nat.log 4 (N/C)+1)*N ≤ 12*C*S.card ∧ ∀ f ∈ S, Collision m r h N f := by
  let P := params hm hh
  refine ⟨P.C,P.Cp,?_⟩
  intro r hr N hN
  let n := Nat.log 4 (N/P.C)
  have he : 0 < N/P.C := Nat.div_pos hN P.Cp
  have hn : P.C*4^n ≤ N := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le P.Cp).mp (Nat.pow_log_le_self _ he.ne')
  have hu : N < 4^(n+1)*P.C :=
    (Nat.div_lt_iff_lt_mul P.Cp).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 4) _)
  obtain ⟨S,hc,hs⟩ := P.many hr hn
  refine ⟨S,?_,hs⟩
  calc
    _ ≤ (n+1)*(4^(n+1)*P.C) := Nat.mul_le_mul_left _ hu.le
    _ = 4*P.C*((n+1)*4^n) := by rw [pow_succ]; ring
    _ ≤ 4*P.C*(3*S.card) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

example : Collision 1 0 1 40 ⟨42, 56, 61, 69⟩ := by
  unfold Collision
  decide

private lemma coordinate_hits (D : Finset ℕ) {M c z : ℕ} (hm : 0 < m) (hc : 0 < c) :
    ((range M).filter fun k => factor m r N z k * c ∈ D).card ≤ D.card := by
  apply card_le_card_of_injOn (fun k => factor m r N z k * c)
  · intro k hk
    exact (mem_filter.mp hk).2
  · intro i _ j _ he
    have hh := Nat.eq_of_mul_eq_mul_right hc he
    unfold factor at hh
    have hq := Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel hh)
    omega

theorem deletion_bound (m h : ℕ) (hm : 0 < m) (hh : 0 < h) :
    ∃ C : ℕ, 0 < C ∧ ∀ r < m, ∀ D : Finset ℕ, ∀ N ≥ C*(4*D.card+1),
      ∃ f : Quad, Collision m r h N f ∧ f.z ∉ D ∧ f.x ∉ D ∧ f.y ∉ D ∧ f.w ∉ D := by
  let P := params hm hh
  refine ⟨P.C,P.Cp,?_⟩
  intro r hr D N hN
  let M := 4*D.card+1
  let f := P.edge 1 1
  let hits := fun c => (range M).filter fun k => factor m r N f.z k * c ∈ D
  have hf : P.Valid 1 1 f := P.valid (by decide) (by decide)
  have hc (c : ℕ) (hp : 0 < c) : (hits c).card ≤ D.card := coordinate_hits D hm hp
  have hcnt : (hits f.z ∪ hits f.x ∪ hits f.y ∪ hits f.w).card ≤ 4*D.card := by
    have hz := hf.pos
    have hx := hz.trans hf.zx
    have hy := hx.trans hf.xy
    have hw := hy.trans hf.yw
    have h1 := card_union_le (hits f.z) (hits f.x)
    have h2 := card_union_le (hits f.z ∪ hits f.x) (hits f.y)
    have h3 := card_union_le (hits f.z ∪ hits f.x ∪ hits f.y) (hits f.w)
    have c1 := hc _ hz
    have c2 := hc _ hx
    have c3 := hc _ hy
    have c4 := hc _ hw
    omega
  have hex : ¬ range M ⊆ hits f.z ∪ hits f.x ∪ hits f.y ∪ hits f.w := by
    intro hs
    have hm' := (card_le_card hs).trans hcnt
    rw [card_range] at hm'
    exact Nat.not_succ_le_self _ hm'
  obtain ⟨k,hk,hout⟩ := Finset.not_subset.mp hex
  simp only [hits,mem_union,mem_filter,hk,true_and,not_or] at hout
  refine ⟨P.out r N 1 1 k, P.place (B:=1) hr (by decide) (by decide) (by decide)
    (mem_range.mp hk) (by simpa only [one_pow,mul_one] using hN), ?_⟩
  exact ⟨hout.1.1.1,hout.1.1.2,hout.1.2,hout.2⟩

theorem necessary_deletions (m h : ℕ) (hm : 0 < m) (hh : 0 < h) :
    ∃ C : ℕ, 0 < C ∧ ∀ r < m, ∀ D : Finset ℕ, ∀ N : ℕ, ∀ A : Set ℕ,
      SidonImage A →
      (∀ a, N < a → h*a ≤ (h+1)*N → a ≡ r [MOD m] → a ∉ D → a ∈ A) →
      N < C*(4*D.card+1) := by
  obtain ⟨C,hp,hC⟩ := deletion_bound m h hm hh
  refine ⟨C,hp,?_⟩
  intro r hr D N A hS hall
  by_contra! hN
  obtain ⟨f,⟨hl,hzx,hxy,hyw,hu,rz,rx,ry,rw1,he⟩,dz,dx,dy,dw⟩ := hC r hr D N hN
  have up (n : ℕ) (hn : n ≤ f.w) : h*n ≤ (h+1)*N := (Nat.mul_le_mul_left h hn).trans hu
  have az := hall f.z hl (up _ (by omega)) rz dz
  have ax := hall f.x (by omega) (up _ (by omega)) rx dx
  have ay := hall f.y (by omega) (up _ hyw.le) ry dy
  have aw := hall f.w (by omega) hu rw1 dw
  have h1 := Nat.pow_lt_pow_left hzx (by decide : 3 ≠ 0)
  have h2 := Nat.pow_lt_pow_left (hzx.trans hxy) (by decide : 3 ≠ 0)
  rcases hS _ ⟨_,az,rfl⟩ _ ⟨_,ax,rfl⟩ _ ⟨_,aw,rfl⟩ _ ⟨_,ay,rfl⟩ he with ha | ha
  · exact h1.ne ha.1
  · exact h2.ne ha.1

end LocalCubes
