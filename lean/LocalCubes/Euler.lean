import Mathlib

namespace LocalCubes

def EulerForm {R : Type*} [CommRing R] (U V H G z x y w : R) : Prop :=
  let L := U^2 + 3*V^2
  G*z = H*((U+3*V)*L-H^3) ∧
  G*x = L^2+(3*V-U)*H^3 ∧
  G*y = (U+3*V)*H^3-L^2 ∧
  G*w = H*(H^3-(U-3*V)*L)

theorem euler_identity {R : Type*} [CommRing R] (U V H : R) :
    let L := U^2 + 3*V^2
    (H*((U+3*V)*L-H^3))^3 + (H*(H^3-(U-3*V)*L))^3 =
      (L^2+(3*V-U)*H^3)^3 + ((U+3*V)*H^3-L^2)^3 := by
  dsimp only
  ring

theorem euler_inverse (A D E : ℚ) (he : A^3+3*A*D^2 = 1+3*E^2)
    (hp : D + A*E ≠ 0) :
    let v := (1-A^3)/(3*(D+A*E))
    let u := A^2+3*v*E
    u^2+3*v^2 = A ∧ u-A^2 = 3*v*E ∧ 1-u*A = 3*v*D := by
  dsimp only
  refine ⟨?_,by ring,?_⟩
  · field_simp
    linear_combination (A^3-1)*he
  · field_simp
    ring

private theorem residue_zero {F : Type*} [Field F] (U V H G a n d : F)
    (ha : a ≠ 0) (h2 : (2:F) ≠ 0) (h3 : (3:F) ≠ 0)
    (h : EulerForm U V H G a a a a) (hs : n*(a+a) = 6*d*V*H) : n = 0 := by
  by_contra hn
  obtain ⟨hz,hx,hy,hw⟩ := h
  have hp : 6*d*V*H ≠ 0 := by rw [← hs, ← two_mul]; exact mul_ne_zero hn (mul_ne_zero h2 ha)
  have hH : H ≠ 0 := right_ne_zero_of_mul hp
  have hV : V ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hp)
  have h6 : (6:F) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hp))
  have hl : U^2+3*V^2 = H^2 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h6 hV) hH)
    linear_combination hx + hy - hz - hw
  have hu : U = H := by
    rw [hl] at hz hw
    apply mul_left_cancel₀ (mul_ne_zero h2 (pow_ne_zero 3 hH))
    linear_combination hw - hz
  rw [hu] at hl
  have h0 : 3*V^2 = 0 := add_left_cancel (hl.trans (add_zero _).symm)
  exact (mul_ne_zero h3 (pow_ne_zero 2 hV)) h0

theorem euler_numerator {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {U V H G z x y w n d : ℤ} (h : EulerForm U V H G z x y w)
    (hH : H ≠ 0) (hnd : G*d = n*H^2)
    {t a : ZMod p} (ha : a ≠ 0)
    (hzt : t*(z : ZMod p) = a) (hxt : t*(x : ZMod p) = a)
    (hyt : t*(y : ZMod p) = a) (hwt : t*(w : ZMod p) = a) :
    (n : ZMod p) = 0 := by
  have ht : t ≠ 0 := left_ne_zero_of_mul (hzt ▸ ha : t*(z : ZMod p) ≠ 0)
  have hz0 : (z : ZMod p) ≠ 0 := right_ne_zero_of_mul (hzt ▸ ha : t*(z : ZMod p) ≠ 0)
  have hxz := mul_left_cancel₀ ht (hxt.trans hzt.symm)
  have hyz := mul_left_cancel₀ ht (hyt.trans hzt.symm)
  have hwz := mul_left_cancel₀ ht (hwt.trans hzt.symm)
  obtain ⟨hz,hx,hy,hw⟩ := h
  have hs : n*(x+y) = 6*d*V*H := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hH)
    calc
      _ = G*d*(x+y) := by rw [hnd]; ring
      _ = d*(G*x+G*y) := by ring
      _ = _ := by rw [hx,hy]; ring
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2:ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    change ((3:ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have rz := congrArg (Int.castRingHom (ZMod p)) hz
  have rx := congrArg (Int.castRingHom (ZMod p)) hx
  have ry := congrArg (Int.castRingHom (ZMod p)) hy
  have rw1 := congrArg (Int.castRingHom (ZMod p)) hw
  have rs := congrArg (Int.castRingHom (ZMod p)) hs
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_sub,
    Int.cast_ofNat, hxz, hyz, hwz] at rz rx ry rw1 rs
  exact residue_zero (F := ZMod p) U V H G z n d hz0 h2 h3 ⟨rz,rx,ry,rw1⟩ rs

private theorem cleared {U V H G z x y w n d : ℤ} (h : EulerForm U V H G z x y w)
    (hH : H ≠ 0) (hG : G ≠ 0) (hnd : G*d = n*H^2)
    (he : z^3+w^3 = x^3+y^3) (hs : x+y ≠ 0) :
    let P := w^2-w*z+z^2
    let Q := y^2-y*x+x^2
    n*P^2*(P*(w-z)+Q*(y-x)) = 2*d*H^2*(P^3-Q^3) := by
  let L := U^2 + 3*V^2
  let P := w^2-w*z+z^2
  let Q := y^2-y*x+x^2
  obtain ⟨hz,hx,hy,hw⟩ := h
  have ha : (w+z)*P = (x+y)*Q := by unfold P Q; linarith only [he]
  have hb : H^2*(w+z) = L*(x+y) := by
    apply mul_left_cancel₀ hG
    unfold L
    linear_combination H^2*(hw+hz) - (U^2+3*V^2)*(hx+hy)
  have hc : P*L = Q*H^2 := by
    apply mul_right_cancel₀ hs
    linear_combination H^2*ha - P*hb
  have hwz : G*(w-z) = 2*H*(H^3-U*L) := by unfold L; linear_combination hw-hz
  have hyx : G*(y-x) = 2*(U*H^3-L^2) := by unfold L; linear_combination hy-hx
  have hd : G*(P*(w-z)+Q*(y-x)) = 2*(P*H^4-Q*L^2) := by
    linear_combination P*hwz + Q*hyx - 2*H*U*hc
  change n*P^2*(P*(w-z)+Q*(y-x)) = 2*d*H^2*(P^3-Q^3)
  apply mul_left_cancel₀ (pow_ne_zero 2 hH)
  calc
    _ = d*P^2*(G*(P*(w-z)+Q*(y-x))) := by
      linear_combination -P^2*(P*(w-z)+Q*(y-x))*hnd
    _ = 2*d*(P^3*H^4-Q*(P*L)^2) := by rw [hd];ring
    _ = _ := by rw [hc];ring

private theorem cube_injective {p : ℕ} [Fact p.Prime] (hp : p % 3 = 2) :
    Function.Injective (fun a : ZMod p => a^3) := by
  intro a b hab
  have hs : a^2 = b^2 := by
    have hh := congrArg (fun x : ZMod p => x^(p/3+1)) hab
    dsimp at hh
    rw [← pow_mul,← pow_mul,show 3*(p/3+1)=p+1 by omega,
      pow_succ,pow_succ,ZMod.pow_card,ZMod.pow_card] at hh
    simpa [sq] using hh
  by_cases ha : a = 0
  · rw [ha,zero_pow (by decide : 2 ≠ 0)] at hs
    exact ha.trans (eq_zero_of_pow_eq_zero hs.symm).symm
  apply mul_left_cancel₀ (pow_ne_zero 2 ha)
  rw [← pow_succ,hs,← pow_succ]
  exact hab

theorem top_pair {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (hmod : p % 3 = 2)
    {U V H G z x y w n d : ℤ} (h : EulerForm U V H G z x y w)
    (hH : H ≠ 0) (hG : G ≠ 0) (hnd : G*d = n*H^2)
    (he : z^3+w^3 = x^3+y^3) (hs : x+y ≠ 0)
    {t a : ZMod p} (ha : a ≠ 0) (hyt : t*(y : ZMod p) = a) (hwt : t*(w : ZMod p) = a) :
    (n : ZMod p) = 0 := by
  have ht : t ≠ 0 := left_ne_zero_of_mul (hwt ▸ ha : t*(w : ZMod p) ≠ 0)
  have hw0 : (w : ZMod p) ≠ 0 := right_ne_zero_of_mul (hwt ▸ ha : t*(w : ZMod p) ≠ 0)
  have hyw := mul_left_cancel₀ ht (hyt.trans hwt.symm)
  have hzx : (x : ZMod p) = z := by
    apply cube_injective hmod
    have hq := congrArg (Int.castRingHom (ZMod p)) he
    simp only [Int.coe_castRingHom,Int.cast_add,Int.cast_pow,hyw] at hq
    exact add_right_cancel hq.symm
  by_cases hwz : (w : ZMod p) = z
  · exact euler_numerator hp h hH hnd ha (by rw [← hwz]; exact hwt)
      (by rw [hzx,← hwz]; exact hwt) hyt hwt
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2:ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    change ((3:ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  let P : ZMod p := (w:ZMod p)^2-w*z+z^2
  have hP : P ≠ 0 := by
    intro hz
    have hneg : -(z:ZMod p) = w := by
      apply cube_injective hmod
      dsimp
      unfold P at hz
      linear_combination -((w:ZMod p)+z)*hz
    have hz' : (z:ZMod p) = -w := neg_eq_iff_eq_neg.mp hneg
    unfold P at hz
    rw [hz'] at hz
    apply (mul_ne_zero h3 (pow_ne_zero 2 hw0))
    linear_combination hz
  have hh := congrArg (Int.castRingHom (ZMod p)) (cleared h hH hG hnd he hs)
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_sub,
    Int.cast_ofNat, hzx, hyw, sub_self, mul_zero] at hh
  change (n:ZMod p)*P^2*(P*(w-z)+P*(w-z)) = 0 at hh
  rw [← two_mul] at hh
  by_contra hn
  exact (mul_ne_zero (mul_ne_zero hn (pow_ne_zero 2 hP))
    (mul_ne_zero h2 (mul_ne_zero hP (sub_ne_zero.mpr hwz)))) hh

end LocalCubes
