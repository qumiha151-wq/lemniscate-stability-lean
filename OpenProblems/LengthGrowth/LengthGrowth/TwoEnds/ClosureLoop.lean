import LengthGrowth.TwoEnds.SmallFeedback

/-! # Joint source contraction with exact nonlinear closure and both rates -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

namespace LinearSolve
variable (H₁ : LinearSolve a n R l m η C)

variable {F : Sources → Loads} {G : Sources → Speeds}

def Fixed (F : Sources → Loads) (G : Sources → Speeds) (x : Sources) : Prop :=
  ‖x‖ ≤ radius R ∧ F x = x.1.1 ∧ G x = x.2 ∧
    Matched n m l (Closing.actual a m l (H₁.data x))

theorem fixed_iff (h : Matching.Front a) (hl : 1 ≤ l) (hm : 1 ≤ m) (x : Sources) :
    H₁.Fixed F G x ↔ ‖x‖ ≤ radius R ∧ ((F x,H₁.feedback x),G x) = x := by
  rw [Fixed,← H₁.feedback_iff h hl hm x]
  exact and_congr_right fun _ => ⟨fun ⟨p,q,e⟩ => Prod.ext (Prod.ext p e) q,
    fun z => ⟨congrArg (fun y : Sources => y.1.1) z,congrArg Prod.snd z,
      congrArg (fun y : Sources => y.1.2) z⟩⟩

theorem solve (h : Matching.Front a) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (c : SmallMap R H₁.feedback) (p : SmallMap R F) (q : SmallMap R G) :
    ∃! x, H₁.Fixed F G x := by
  have e := (p.pair c).pair q
  simp_rw [H₁.fixed_iff h hl hm]
  exact closed_contract _ (radius_pos _) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (e.zero.trans_eq (by ring)) e.lip

theorem prescribed (h : Matching.Front a) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (c : SmallMap R H₁.feedback) {f : Loads} {g : Speeds}
    (p : ‖f‖ ≤ radius R/2) (q : ‖g‖ ≤ radius R/2) :
    ∃! z : Targets, ‖z‖ ≤ radius R ∧
      Matched n m l (Closing.actual a m l (H₁.data ((f,z),g))) := by
  obtain ⟨⟨⟨i,z⟩,j⟩,⟨b,e₁,e₂,k⟩,d⟩ := H₁.solve h hl hm c
    (SmallMap.constant p) (SmallMap.constant q)
  change f = i at e₁
  change g = j at e₂
  subst i j
  refine ⟨z,⟨(norm_snd_le (f,z)).trans ((norm_fst_le ((f,z),g)).trans b),k⟩,?_⟩
  rintro y ⟨u,v⟩
  have s : ‖((f,y),g)‖ ≤ radius R := by
    rw [Prod.norm_def,Prod.norm_def]
    exact max_le (max_le (by linarith [radius_pos R]) u) (by linarith [radius_pos R])
  exact congrArg (fun x : Sources => x.1.2) (d ((f,y),g) ⟨s,rfl,rfl,v⟩)

end LinearSolve
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.LinearSolve.fixed_iff
#print axioms LengthGrowth.TwoEnds.Motion.LinearSolve.solve
#print axioms LengthGrowth.TwoEnds.Motion.LinearSolve.prescribed
