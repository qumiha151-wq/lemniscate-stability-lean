import SolitonClassification.MomentOrbit

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

/-- Rigid motion preserving orientation at matching arclength. -/
def Direct (p q : ClosedUnitFrenetCurve) : Prop :=
  ∃ A B u w : ℝ, A^2+B^2=1 ∧
    (∀ t, q.x t=u+front A B (p.x t) (p.y t)) ∧
    (∀ t, q.y t=w+side A B (p.x t) (p.y t))

variable {p q : ClosedUnitFrenetCurve}

theorem Direct.curvature (h : Direct p q) : p.k=q.k := by
  obtain ⟨A,B,u,w,H,X,Y⟩ := h
  have tx : q.tx=fun t => front A B (p.tx t) (p.ty t) := by
    funext t
    have g := q.dx t
    rw [funext X] at g
    exact g.unique ((front_rate (p.dx t) (p.dy t) A B).const_add u)
  have ty : q.ty=fun t => side A B (p.tx t) (p.ty t) := by
    funext t
    have g := q.dy t
    rw [funext Y] at g
    exact g.unique ((side_rate (p.dx t) (p.dy t) A B).const_add w)
  funext t
  have c := front_rate (p.dtx t) (p.dty t) A B
  have d := side_rate (p.dtx t) (p.dty t) A B
  rw [←tx] at c
  rw [←ty] at d
  have a := c.unique (q.dtx t)
  have b := d.unique (q.dty t)
  have j : -p.k t*q.ty t = -q.k t*q.ty t := by
    rw [ty] at a ⊢
    simp only [front,side] at a ⊢
    linarith
  have l : p.k t*q.tx t = q.k t*q.tx t := by
    rw [tx] at b ⊢
    simp only [front,side] at b ⊢
    linarith
  linear_combination q.tx t*l - q.ty t*j - (p.k t-q.k t)*(q.unit t)

theorem constant_derivative {f : ℝ → ℝ}
    (d : ∀ t, HasDerivAt f 0 t) (s : ℝ) :
    f s=f 0 :=
  is_const_of_deriv_eq_zero (show Differentiable ℝ f from fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) s 0

theorem direct_of_curvature (e : p.k=q.k) : Direct p q := by
  let a := fun t => p.tx t*q.tx t+p.ty t*q.ty t
  let b := fun t => p.ty t*q.tx t-p.tx t*q.ty t
  have A (t) : a t=a 0 := by
    apply constant_derivative (f:=a) _ t
    intro s
    apply (((p.dtx s).mul (q.dtx s)).add ((p.dty s).mul (q.dty s))).congr_deriv
    rw [e]
    ring
  have B (t) : b t=b 0 := by
    apply constant_derivative (f:=b) _ t
    intro s
    apply (((p.dty s).mul (q.dtx s)).sub ((p.dtx s).mul (q.dty s))).congr_deriv
    rw [e]
    ring
  have tx (t) : q.tx t=front (a 0) (b 0) (p.tx t) (p.ty t) := by
    rw [←A t,←B t]
    unfold a b front
    linear_combination -q.tx t*(p.unit t)
  have ty (t) : q.ty t=side (a 0) (b 0) (p.tx t) (p.ty t) := by
    rw [←A t,←B t]
    unfold a b side
    linear_combination -q.ty t*(p.unit t)
  let X := fun t => q.x t - front (a 0) (b 0) (p.x t) (p.y t)
  let Y := fun t => q.y t - side (a 0) (b 0) (p.x t) (p.y t)
  refine ⟨a 0,b 0,X 0,Y 0,?_,fun t => ?_,fun t => ?_⟩
  · unfold a b
    linear_combination (q.tx 0^2+q.ty 0^2)*(p.unit 0)+q.unit 0
  · apply sub_eq_iff_eq_add.mp
    apply constant_derivative (f:=X) _ t
    intro s
    apply ((q.dx s).sub (front_rate (p.dx s) (p.dy s) (a 0) (b 0))).congr_deriv
    rw [tx s,sub_self]
  · apply sub_eq_iff_eq_add.mp
    apply constant_derivative (f:=Y) _ t
    intro s
    apply ((q.dy s).sub (side_rate (p.dx s) (p.dy s) (a 0) (b 0))).congr_deriv
    rw [ty s,sub_self]

theorem similar_iff_direct (m n : Marked) :
    Similar m n ↔ ∃ (s d : ℝ) (hd : 0<d), n.curve.period=d*m.curve.period ∧
      Direct (m.change s hd) n.curve := by
  constructor
  · rintro ⟨s,d,hd,per,k⟩
    exact ⟨s,d,hd,per,direct_of_curvature (funext fun t => (k t).symm)⟩
  · rintro ⟨s,d,hd,per,g⟩
    exact ⟨s,d,hd,per,fun t => congrFun g.curvature.symm t⟩

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Direct.curvature
#print axioms ClosedSimilarity.ShapeMoments.direct_of_curvature
#print axioms ClosedSimilarity.ShapeMoments.similar_iff_direct
