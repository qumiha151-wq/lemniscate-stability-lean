import LemniscateSpectrum.Cyclic
import LemniscateSpectrum.Band
import LemniscateSpectrum.Comparison

/-! Simplicity and absence of higher chains on every cover. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace LemniscateSpectrum
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

namespace Cell
variable {P : ℝ} (C : Cell P) {n : ℕ} {X : Jet}

theorem rotation_full : C.Full 0 C.rotation := by
  refine ⟨C.rotation_smooth,fun t => ?_⟩
  simp only [op,rotation]; ring

theorem rotation_period : Function.Periodic C.rotation.f P :=
  fun t => by simp only [rotation,C.wperiod t]

theorem rotation_is_mode (n : ℕ) : C.PeriodicMode n 0 := by
  obtain ⟨t,_,v⟩ := C.neutral.1.nz
  exact ⟨C.rotation,C.rotation_full,C.rotation_period.nat_mul n,t,v⟩

theorem periodic_kernel (s : C.Full 0 X) (p : Function.Periodic X.f P) (t : ℝ) :
    X.f t = X.y 0 * C.rotation.f t := by
  have a : Jet.Twist P 1 X.f := fun x => by rw [one_mul,p x]
  have v := s.lin C.rotation_full 1 (-(X.y 0))
  have b : C.State 1 0 (X.lin C.rotation 1 (-(X.y 0))) :=
    ⟨v.smooth,(a.seam s.smooth norm_one).1.lin C.neutral.1.seam _ _,v.restrict⟩
  have z := b.trivial norm_one (by norm_num) (by simp [Jet.lin,C.neutral.1.slope])
  obtain ⟨e,f,g,h,_⟩ := v.smooth.zero C.pos z 0 (left_mem_Icc.mpr C.pos.le)
  have k := v.zero (by simp only [Jet.data,e,f,g,h]; rfl) t
  have u := congrArg Prod.fst k
  change 1 * X.f t + -(X.y 0)*C.rotation.f t = 0 at u
  rw [one_mul,neg_mul] at u
  exact sub_eq_zero.mp u
end Cell

namespace Profile
variable {P : ℝ} (Q : Profile P) {n : ℕ} {X : Jet}

theorem kernel (h : 0 < n) (s : Q.cell.Full 0 X) (p : Function.Periodic X.f (n*P))
    (t : ℝ) : X.f t = X.y 0 * Q.cell.rotation.f t := by
  apply Q.cell.periodic_kernel s _ t
  apply s.descend h p
  intro z _ m
  exact (Q.zero_root z).mp ((Q.cell.root_iff z.norm_coe (by norm_num)).mpr m)

theorem negative (h : 0 < n) {w : ℂ} (r : Q.cell.PeriodicMode n w) (v : w ≠ 0) :
    w.re < 0 := by
  obtain ⟨z,_,e⟩ := (Q.cell.floquet w h).mp r
  exact (Q.stable z e).resolve_right (fun k => v k.1)

end Profile

end

section

namespace Cell
variable {P : ℝ} {C : Cell P} {w ζ : ℂ} {X Y : Jet} {n : ℕ}

theorem Full.simple (s : C.Full w X) (h : -(1/4) < w.re)
    (u : ‖ζ‖ = 1) (tx : Jet.Twist P ζ X.f) (v : ∃ t, X.f t ≠ 0)
    (a : Y.Smooth) (ty : Jet.Twist P ζ Y.f)
    (e : ∀ t, C.op Y t = w*Y.f t+X.f t) : False := by
  obtain ⟨px,jx⟩ := tx.seam s.smooth u
  obtain ⟨py,jy⟩ := ty.seam a u
  have r : C.State ζ w X := ⟨s.smooth,px,s.restrict⟩
  have g := r.normalize u (by linarith) (s.local_nonzero v)
  let b := (X.y 0)⁻¹
  apply g.simple u (by rw [Jet.jump_lin,jx]; ring) h (a.lin a b 0) (py.lin py _ _)
    (by rw [Jet.jump_lin,jy];ring)
  intro t _
  rw [C.op_lin,e t]
  simp only [Jet.lin,b];ring

theorem project_chain (e : ∀ t, C.op Y t = w*Y.f t+X.f t) (n : ℕ) (a : ℂ) (t : ℝ) :
    C.op (Y.project P n a) t = w * (Y.project P n a).f t + (X.project P n a).f t := by
  rw [op_project]
  simp only [cyclic,Jet.project,e,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => by ring)

/-- No generalized eigenvector of rank two anywhere in this half-plane.
This includes the neutral mode on every cover. -/
theorem Full.no_chain (s : C.Full w X) (hn : 0 < n) (h : -(1/4) < w.re)
    (p : Function.Periodic X.f (n*P)) (v : ∃ t, X.f t ≠ 0)
    (a : Y.Smooth) (b : Function.Periodic Y.f (n*P)) :
    ¬ (∀ t, C.op Y t = w*Y.f t+X.f t) := by
  intro e
  obtain ⟨t,ht⟩ := v
  obtain ⟨z,q,k⟩ := component_ne (P:=P) hn ht
  have f : (z:ℂ)^n = 1 := by rw [←Circle.coe_pow,q,Circle.coe_one]
  have u : ‖(z:ℂ)⁻¹‖ = 1 := by rw [norm_inv,z.norm_coe,inv_one]
  exact (s.project n z).simple h u (Jet.cycle_twist p f z.coe_ne_zero) ⟨t,k⟩
    (a.project P n z) (Jet.cycle_twist b f z.coe_ne_zero) (project_chain e n z)

end Cell

end

section

namespace Jet
variable {P : ℝ} {ζ : ℂ} {X : Jet}

def bar (X : Jet) : Jet :=
  ⟨fun x => conj (X.f x),fun x => conj (X.y x),fun x => conj (X.h x),
    fun x => conj (X.j x),fun x => conj (X.l x)⟩

theorem bar_deriv {f : ℝ → ℂ} {x : ℝ} {b : ℂ} (h : HasDerivAt f b x) :
    HasDerivAt (fun t => conj (f t)) (conj b) x :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x h

theorem Smooth.bar (s : X.Smooth) : X.bar.Smooth :=
  ⟨fun x => bar_deriv (s.df x),fun x => bar_deriv (s.dy x),fun x => bar_deriv (s.dh x),
    fun x => bar_deriv (s.dj x),s.cl.star⟩

theorem Matches.bar (s : X.Matches P ζ) : X.bar.Matches P (conj ζ) := by
  constructor <;> simp only [Jet.bar,s.m0,s.m1,s.m3,map_mul]

end Jet

namespace Cell
variable {P : ℝ} {C : Cell P} {z : Circle} {w : ℂ}

theorem Mode.conjugate (r : C.Mode z w) : C.Mode (z⁻¹:Circle) (conj w) := by
  obtain ⟨X,s,j,t,h,v⟩ := r
  rw [Circle.coe_inv,Complex.inv_eq_conj z.norm_coe]
  refine ⟨X.bar,⟨s.smooth.bar,s.seam.bar,?_⟩,?_,t,h,?_⟩
  · intro x hx
    have m := congrArg (fun a : ℂ => conj a) (s.eqn x hx)
    simpa only [op,Jet.bar,map_mul,map_sub,map_add,map_neg,map_div₀,map_pow,map_ofNat,
      Complex.conj_ofReal] using m
  · simpa only [Jet.jump,Jet.bar,map_sub,map_mul,map_zero] using congrArg (conj : ℂ →+* ℂ) j
  · intro k
    apply v
    simpa only [Jet.bar,starRingEnd_self_apply,map_zero] using congrArg (conj : ℂ →+* ℂ) k
end Cell

namespace Profile
variable {P : ℝ} (Q : Profile P) (z : Circle)

theorem band_le_inv : Q.band z ≤ Q.band z⁻¹ := by
  rcases Q.band_cases z with ⟨h,r⟩|⟨h,_⟩
  · have m := ((Q.cell.root_iff z.norm_coe (by rw [Complex.ofReal_re];linarith)).mp r).conjugate
    rw [Complex.conj_ofReal] at m
    simpa only [Complex.ofReal_re] using Q.edge_le m
  · rw [h]; exact (Q.band_mem _).1

theorem band_inv : Q.band z⁻¹ = Q.band z :=
  le_antisymm (by simpa only [inv_inv] using Q.band_le_inv z⁻¹) (Q.band_le_inv z)
end Profile

end

section

namespace Profile
variable {P : ℝ} (Q : Profile P)

/-- The support function, up to a constant factor. This ensures the
nonzero periodic spectrum used to define the gap is nonempty. -/
def dilation : Jet where
  f x := Complex.ofReal (Q.q x ^ 3)
  y x := Complex.ofReal (3 * Q.q x^2 * Q.p x)
  h x := Complex.ofReal (3 * Q.q x - 6 * Q.q x^5)
  j x := Complex.ofReal ((3-30*Q.q x^4)*Q.p x)
  l x := Complex.ofReal (-63*Q.q x^3+90*Q.q x^7)

theorem dilation_smooth : Q.dilation.Smooth := by
  constructor
  · intro x
    simp only [dilation]
    apply HasDerivAt.ofReal_comp
    apply ((Q.dq x).pow 3).congr_deriv
    ring
  · intro x
    simp only [dilation]
    apply HasDerivAt.ofReal_comp
    apply ((((Q.dq x).pow 2).const_mul 3).mul (Q.dp x)).congr_deriv
    try simp only [Pi.pow_apply]
    linear_combination 3 * Q.q x * Q.energy x
  · intro x
    simp only [dilation]
    apply HasDerivAt.ofReal_comp
    apply (((Q.dq x).const_mul 3).sub (((Q.dq x).pow 5).const_mul 6)).congr_deriv
    ring
  · intro x
    simp only [dilation]
    apply HasDerivAt.ofReal_comp
    apply (((((Q.dq x).pow 4).const_mul 30).const_sub 3).mul (Q.dp x)).congr_deriv
    try simp only [Pi.pow_apply]
    linear_combination -60 * Q.q x^3 * Q.energy x
  · have u := Q.cq
    simp only [dilation]
    fun_prop

theorem dilation_mode : Q.cell.Mode (-1) (-30) := by
  refine ⟨Q.dilation,⟨Q.dilation_smooth,⟨?_,?_,?_⟩,?_⟩,?_,0,
    left_mem_Icc.mpr Q.pos.le,?_⟩
  all_goals try norm_num [dilation,Jet.jump,Q.start,Q.finish,Q.start_p,Q.end_p]
  intro x _
  have d := congrArg Complex.ofReal (Q.energy x)
  simp only [Cell.op,cell]
  push_cast at d ⊢
  linear_combination -(225/2:ℂ)*(Q.q x:ℂ)^3*d

theorem nonempty (m : ℕ) : Q.cell.PeriodicMode (2*m) (-30) := by
  have s : Q.cell.Mode ((-1:Circle):ℂ) (-30) := by
    rw [Circle.coe_neg,Circle.coe_one]; exact Q.dilation_mode
  apply s.repeat
  apply Circle.ext
  rw [Circle.coe_pow,Circle.coe_neg,Circle.coe_one,pow_mul]
  norm_num

end Profile

end

end LemniscateSpectrum
