import SolitonClassification.ArcAnswer

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

/-- Remove only the length, with all four initial coefficients fixed. -/
abbrev Quad := Fin 4 → ℝ
def cut (p : Signature) : Quad := ![p 1,p 2,p 3,p 4]
def attach (q : Quad) (r : ℝ) : Signature := ![r,q 0,q 1,q 2,q 3]

theorem attach_cut (p : Signature) : attach (cut p) (p 0)=p := by
  funext i
  fin_cases i <;> rfl

theorem cut_attach (q : Quad) (r : ℝ) : cut (attach q r)=q := by
  funext i
  fin_cases i <;> rfl

variable {p q : Signature} {m : Marked}

theorem same_route (h : cut p=cut q) : route p=route q := by
  have d : p 1=q 1 := congrFun h 0
  have a : p 2=q 2 := congrFun h 1
  have b : p 3=q 3 := congrFun h 2
  have c : p 4=q 4 := congrFun h 3
  have e : initial p=initial q := by
    funext i
    cases i <;> simp [initial,a]
  have f : F (coeff p)=F (coeff q) := by
    funext x i
    cases i <;> simp [F,field,last,coeff,d,b,c]
  have w := sole (b:=coeff p) (f:=route q) (fun t => by rw [f];exact route_rate q t)
  rw [route_zero,←e] at w
  exact w

theorem same_equilibrium (h : cut p=cut q) : equilibrium p ↔ equilibrium q := by
  have d : p 1=q 1 := congrFun h 0
  have a : p 2=q 2 := congrFun h 1
  have b : p 3=q 3 := congrFun h 2
  have c : p 4=q 4 := congrFun h 3
  rw [equilibrium,equilibrium,d,a,b,c]

theorem same_selection (h : cut p=cut q) : selected p=selected q := by
  have d : p 1=q 1 := congrFun h 0
  have a : p 2=q 2 := congrFun h 1
  have b : p 3=q 3 := congrFun h 2
  have c : p 4=q 4 := congrFun h 3
  funext t
  unfold selected tangential normal
  rw [same_route h,d,a,b,c]

theorem preferred (d : Canonical p) : ∀ t, selected p t := by
  obtain ⟨m,h,rfl⟩ := ((classification p).mp d).exists
  exact fun t => (compare h.toAnchored t).mpr (h.top t)

theorem repeat_iff (h : cut p=cut q) (d : Canonical p) :
    Canonical q ↔ 0<q 0 ∧ Function.Periodic (route p) (q 0) := by
  rw [same_route h,←periodic_iff]
  refine ⟨fun e => ⟨e.1,e.2.1⟩,fun e => ⟨e.1,e.2,?_,?_⟩⟩
  · intro w
    have i : p 1=q 1 := congrFun h 0
    exact i.symm.trans (d.2.2.1 ((same_equilibrium h).mpr w))
  · intro _ t _
    rw [←same_selection h]
    exact preferred d t

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.same_route
#print axioms ClosedSimilarity.ShapeMoments.Shooting.repeat_iff
