import Mathlib

namespace LocalCubes

structure Quad where
  z : ℕ
  x : ℕ
  y : ℕ
  w : ℕ
  deriving DecidableEq

def scale (t : ℕ) (f : Quad) : Quad := ⟨t*f.z, t*f.x, t*f.y, t*f.w⟩

def Collision (m r h N : ℕ) (f : Quad) : Prop :=
  N < f.z ∧ f.z < f.x ∧ f.x < f.y ∧ f.y < f.w ∧ h*f.w ≤ (h+1)*N ∧
  f.z ≡ r [MOD m] ∧ f.x ≡ r [MOD m] ∧ f.y ≡ r [MOD m] ∧ f.w ≡ r [MOD m] ∧
  f.z^3 + f.w^3 = f.x^3 + f.y^3

structure Params (m h : ℕ) where
  u : ℕ
  v : ℕ
  K : ℕ
  e : ℕ
  hm : 0 < m
  hh : 0 < h
  hv : v = 2*h*m+1
  hu : u = v+m
  hK : K = 12*u^2*(u^6-v^6)
  he : e = 6*m*(2*h+1)*(v*K+12*v*u^4+u*K+12*u^2*v^3+1)

def params {m h : ℕ} (hm : 0 < m) (hh : 0 < h) : Params m h :=
  let v := 2*h*m+1
  let u := v+m
  let K := 12*u^2*(u^6-v^6)
  ⟨u,v,K,6*m*(2*h+1)*(v*K+12*v*u^4+u*K+12*u^2*v^3+1),hm,hh,rfl,rfl,rfl,rfl⟩

variable {m h : ℕ} (P : Params m h)

namespace Params

lemma e6 : 6 ∣ P.e := by
  rw [P.he]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

lemma em : m ∣ P.e := by
  rw [P.he]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _

lemma ep : 0 < P.e := by rw [P.he]; have := P.hm; positivity
lemma vp : 0 < P.v := by rw [P.hv]; omega
lemma up : 0 < P.u := by rw [P.hu]; have := P.hm; omega

def D := (P.u+1)*(2*P.e+1)^2
def C := 4*h*m*P.D

lemma Cp : 0 < P.C := by
  have := P.hm
  have := P.hh
  unfold C D
  positivity

def q (i : ℕ) := P.e*i+1

def form (Q R : ℕ) : Quad :=
  ⟨P.v*Q^2 - (P.v*P.K*R^2+12*P.v*P.u^4*Q*R),
   P.v*Q^2 + 12*P.v*P.u^4*Q*R - P.v*P.K*R^2,
   P.u*Q^2 + P.u*P.K*R^2 - 12*P.u^2*P.v^3*Q*R,
   P.u*Q^2 + P.u*P.K*R^2 + 12*P.u^2*P.v^3*Q*R⟩

def edge (i j : ℕ) := P.form (P.q i) (m*j)

structure Valid (i j : ℕ) (f : Quad) : Prop where
  pos : 0 < f.z
  zx : f.z < f.x
  xy : f.x < f.y
  yw : f.y < f.w
  width : 2*h*f.w ≤ (2*h+1)*f.z
  height : f.w ≤ (P.u+1)*(P.q i)^2
  rz : f.z ≡ 1 [MOD m]
  rx : f.x ≡ 1 [MOD m]
  ry : f.y ≡ 1 [MOD m]
  rw1 : f.w ≡ 1 [MOD m]
  cubes : f.z^3 + f.w^3 = f.x^3 + f.y^3
  gap : f.x = f.z + (24*P.v*P.u^4*m)*(P.q i)*j
  total : P.u*(f.z+f.x)+P.v*(f.y+f.w) = 4*P.u*P.v*(P.q i)^2

private lemma identity (Q R z x y w : ℕ)
    (hz : z + (P.v*P.K*R^2+12*P.v*P.u^4*Q*R) = P.v*Q^2)
    (hx : x + P.v*P.K*R^2 = P.v*Q^2 + 12*P.v*P.u^4*Q*R)
    (hy : y + 12*P.u^2*P.v^3*Q*R = P.u*Q^2 + P.u*P.K*R^2)
    (hw : w = P.u*Q^2 + P.u*P.K*R^2 + 12*P.u^2*P.v^3*Q*R) :
    z^3 + w^3 = x^3 + y^3 := by
  have huv : P.v^6 ≤ P.u^6 := Nat.pow_le_pow_left (by rw [P.hu]; omega) _
  zify at hz hx hy hw ⊢
  rw [eq_sub_of_add_eq hz, eq_sub_of_add_eq hx, eq_sub_of_add_eq hy, hw,
    P.hK, Nat.cast_mul, Nat.cast_sub huv]
  push_cast
  ring

private lemma small {i j : ℕ} (ji : j ≤ i) :
    let Q := P.q i
    let R := m*j
    (2*h+1)*(P.v*P.K*R^2+12*P.v*P.u^4*Q*R+P.u*P.K*R^2+12*P.u^2*P.v^3*Q*R) < Q^2 := by
  let S := P.v*P.K+12*P.v*P.u^4+P.u*P.K+12*P.u^2*P.v^3
  let Q := P.q i
  let R := m*j
  have hq : 0 < Q := Nat.succ_pos _
  have hr : (2*h+1)*(S+1)*R < Q := by
    change (2*h+1)*(S+1)*(m*j) < P.e*i+1
    rw [P.he]
    change _ < 6*m*(2*h+1)*(S+1)*i+1
    apply Nat.lt_add_one_of_le
    calc
      _ ≤ (2*h+1)*(S+1)*(m*i) := by gcongr
      _ = m*(2*h+1)*(S+1)*i := by ring
      _ ≤ 6*m*(2*h+1)*(S+1)*i := by gcongr; omega
  have hrq : R ≤ Q := le_trans (Nat.le_mul_of_pos_left R (by positivity)) hr.le
  calc
    _ ≤ (2*h+1)*(P.v*P.K*(Q*R)+12*P.v*P.u^4*Q*R+P.u*P.K*(Q*R)+12*P.u^2*P.v^3*Q*R) := by
      have hh : R^2 ≤ Q*R := by rw [sq]; gcongr
      gcongr
    _ = (2*h+1)*S*R*Q := by unfold S; ring
    _ < Q^2 := by
      rw [sq]
      exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt (by gcongr; omega) hr) hq

private lemma residue {i j z x y w : ℕ}
    (hz : z + (P.v*P.K*(m*j)^2+12*P.v*P.u^4*P.q i*(m*j)) = P.v*(P.q i)^2)
    (hx : x + P.v*P.K*(m*j)^2 = P.v*(P.q i)^2 + 12*P.v*P.u^4*P.q i*(m*j))
    (hy : y + 12*P.u^2*P.v^3*P.q i*(m*j) = P.u*(P.q i)^2 + P.u*P.K*(m*j)^2)
    (hw : w = P.u*(P.q i)^2 + P.u*P.K*(m*j)^2 + 12*P.u^2*P.v^3*P.q i*(m*j)) :
    z ≡ 1 [MOD m] ∧ x ≡ 1 [MOD m] ∧ y ≡ 1 [MOD m] ∧ w ≡ 1 [MOD m] := by
  have hv : P.v ≡ 1 [MOD m] := by rw [P.hv]; simp [Nat.ModEq, Nat.add_mod]
  have hu : P.u ≡ 1 [MOD m] := by rw [P.hu]; simpa [Nat.ModEq] using hv
  have hq : P.q i ≡ 1 [MOD m] := by
    simpa [q] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left P.em i)).add_right 1
  have hr : m*j ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have a := (hr.pow 2).mul_left (P.v*P.K)
  have b := hr.mul_left (12*P.v*P.u^4*P.q i)
  have c := (hr.pow 2).mul_left (P.u*P.K)
  have d := hr.mul_left (12*P.u^2*P.v^3*P.q i)
  have l := hv.mul (hq.pow 2)
  have t := hu.mul (hq.pow 2)
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, one_pow, mul_one] at a b c d l t
  refine ⟨(a.add b).add_right_cancel ?_, a.add_right_cancel ?_, d.add_right_cancel ?_, ?_⟩
  · rw [hz, add_zero, add_zero]; exact l
  · rw [hx]; exact l.add b
  · rw [hy]; exact t.add c
  · rw [hw]; simpa using (t.add c).add d

private lemma total_aux (Q R z x y w : ℕ)
    (hz : z + (P.v*P.K*R^2+12*P.v*P.u^4*Q*R) = P.v*Q^2)
    (hx : x + P.v*P.K*R^2 = P.v*Q^2 + 12*P.v*P.u^4*Q*R)
    (hy : y + 12*P.u^2*P.v^3*Q*R = P.u*Q^2 + P.u*P.K*R^2)
    (hw : w = P.u*Q^2 + P.u*P.K*R^2 + 12*P.u^2*P.v^3*Q*R) :
    P.u*(z+x)+P.v*(y+w) = 4*P.u*P.v*Q^2 := by
  zify at hz hx hy hw ⊢
  rw [eq_sub_of_add_eq hz, eq_sub_of_add_eq hx, eq_sub_of_add_eq hy, hw]
  ring

private lemma order_aux {a b c d X z x y w : ℕ}
    (huv : P.v*X + m*X = P.u*X)
    (hv : 2*h*m*X+X = P.v*X)
    (hs : (2*h+1)*(a+b+c+d) < X) (hb : 0 < b) (hd : 0 < d)
    (hz : z + (a+b) = P.v*X)
    (hx : x + a = P.v*X + b)
    (hy : y + d = P.u*X + c)
    (hw : w = P.u*X + c + d) :
    0 < z ∧ z < x ∧ x < y ∧ y < w ∧ 2*h*w ≤ (2*h+1)*z ∧ w ≤ (P.u+1)*X := by
  have hm := Nat.le_mul_of_pos_left X P.hm
  have he : a+b+c+d < X := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hs
  have hh : X ≤ P.v*X := by omega
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
  · have eq : w + P.v*X = z + P.v*X + m*X + (a+b+c+d) := by omega
    linarith only [hs, hv, hz, eq, congrArg (fun t => 2*h*t) eq,
      Nat.zero_le c, Nat.zero_le d]
  · rw [add_mul, one_mul]
    omega

theorem valid {i j : ℕ} (hj : 0 < j) (ji : j ≤ i) :
    P.Valid i j (P.edge i j) := by
  let Q := P.q i
  let R := m*j
  let a := P.v*P.K*R^2
  let b := 12*P.v*P.u^4*Q*R
  let c := P.u*P.K*R^2
  let d := 12*P.u^2*P.v^3*Q*R
  let f := P.edge i j
  have hp := P.vp
  have hu := P.up
  have hq : 0 < Q := Nat.succ_pos _
  have hr : 0 < R := Nat.mul_pos P.hm hj
  have hs : (2*h+1)*(a+b+c+d) < Q^2 := P.small ji
  have he : a+b+c+d < Q^2 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hs
  have hv := Nat.le_mul_of_pos_left (Q^2) hp
  have huq := Nat.le_mul_of_pos_left (Q^2) hu
  have hz : f.z + (a+b) = P.v*Q^2 := Nat.sub_add_cancel (show a+b ≤ P.v*Q^2 by omega)
  have hx : f.x + a = P.v*Q^2+b := Nat.sub_add_cancel (show a ≤ P.v*Q^2+b by omega)
  have hy : f.y + d = P.u*Q^2+c := Nat.sub_add_cancel (show d ≤ P.u*Q^2+c by omega)
  have hw : f.w = P.u*Q^2+c+d := rfl
  have hb : 0 < b := by unfold b; positivity
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨hzp, hzx, hxy, hyw, hwi, hhe⟩ := P.order_aux
    (by rw [P.hu, add_mul]) (by rw [P.hv, add_mul, one_mul]) hs hb hd hz hx hy hw
  obtain ⟨rz, rx, ry, rw1⟩ := P.residue (i:=i) (j:=j) hz hx hy hw
  refine ⟨hzp,hzx,hxy,hyw,hwi,hhe,rz,rx,ry,rw1, P.identity Q R _ _ _ _ hz hx hy hw,
    ?_, P.total_aux Q R _ _ _ _ hz hx hy hw⟩
  have hgap : f.x = f.z + 2*b := by omega
  change f.x = f.z + _ * Q * j
  rw [hgap]
  unfold b R
  ring

private lemma recover {Q Q' j j' t t' : ℕ} (ht : 0 < t) (hq : 0 < Q) (hq' : 0 < Q')
    (hc : Nat.Coprime Q j) (hc' : Nat.Coprime Q' j')
    (ha : t*Q^2 = t'*Q'^2) (hb : t*Q*j = t'*Q'*j') :
    Q = Q' ∧ j = j' ∧ t = t' := by
  have he : Q*j' = Q'*j := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ht hq)
    calc
      _ = t*Q^2*j' := by ring
      _ = t'*Q'^2*j' := by rw [ha]
      _ = (t'*Q'*j')*Q' := by ring
      _ = _ := by rw [← hb]; ring
  have heq : Q = Q' := Nat.dvd_antisymm
    (hc.dvd_of_dvd_mul_right (he ▸ dvd_mul_right Q j' : Q ∣ Q'*j))
    (hc'.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right Q' j : Q' ∣ Q*j'))
  subst Q'
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hq he.symm, Nat.eq_of_mul_eq_mul_right (by positivity) ha⟩

theorem unique {i i' j j' t t' : ℕ} {f f' : Quad}
    (ht : 0 < t) (hc : Nat.Coprime (P.q i) j) (hc' : Nat.Coprime (P.q i') j')
    (hf : P.Valid i j f) (hf' : P.Valid i' j' f') (he : scale t f = scale t' f') :
    i = i' ∧ j = j' ∧ t = t' := by
  have hm := P.hm
  have hu := P.up
  have hv := P.vp
  have hz : t*f.z = t'*f'.z := congrArg Quad.z he
  have hx : t*f.x = t'*f'.x := congrArg Quad.x he
  have hy : t*f.y = t'*f'.y := congrArg Quad.y he
  have hw : t*f.w = t'*f'.w := congrArg Quad.w he
  have ha : t*(P.q i)^2 = t'*(P.q i')^2 := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 4*P.u*P.v)
    calc
      _ = t*(4*P.u*P.v*(P.q i)^2) := by ring
      _ = P.u*(t*f.z+t*f.x)+P.v*(t*f.y+t*f.w) := by rw [← hf.total]; ring
      _ = t'*(4*P.u*P.v*(P.q i')^2) := by rw [hz,hx,hy,hw,← hf'.total]; ring
      _ = _ := by ring
  have hb : t*P.q i*j = t'*P.q i'*j' := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 24*P.v*P.u^4*m)
    rw [hf.gap,hf'.gap,mul_add,mul_add,hz] at hx
    simpa only [mul_assoc, mul_comm, mul_left_comm] using Nat.add_left_cancel hx
  obtain ⟨heq, res⟩ := recover ht (Nat.succ_pos _) (Nat.succ_pos _) hc hc' ha hb
  exact ⟨Nat.eq_of_mul_eq_mul_left P.ep (Nat.succ.inj heq),res⟩

end Params
end LocalCubes
