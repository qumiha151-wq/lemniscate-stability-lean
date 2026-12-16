import SolitonClassification.MomentExtract

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {m n : Marked}

theorem Marked.physical_unique (eq : m.data=n.data) (et : m.travel=n.travel) :
    m=n := by
  have ep : m.curve.period=n.curve.period := congrFun eq .len
  have ea : m.dil=n.dil := congrFun eq .dil
  have eb : m.rot=n.rot := congrFun eq .rot
  have eu : m.vx=n.vx := congrFun eq .dx
  have ew : m.vy=n.vy := congrFun eq .dy
  have e (s : ℝ) : m.physical s=n.physical s := by
    have h := congrFun et (s/m.curve.period)
    rw [travel,travel,←ep,div_mul_cancel₀ _ m.curve.period_pos.ne'] at h
    exact h
  have x : m.curve.x=n.curve.x := funext fun s => congrFun (e s) .x
  have y : m.curve.y=n.curve.y := funext fun s => congrFun (e s) .y
  have tx : m.curve.tx=n.curve.tx := funext fun s => congrFun (e s) .tx
  have ty : m.curve.ty=n.curve.ty := funext fun s => congrFun (e s) .ty
  have k : m.curve.k=n.curve.k := funext fun s => congrFun (e s) .k
  have v : m.curve.v=n.curve.v := funext fun s => congrFun (e s) .v
  have w : m.curve.w=n.curve.w := by
    funext s
    rw [←m.edge,←n.edge,eq,e]
  clear eq et e
  cases m with
  | mk c a b u r h =>
    cases n with
    | mk C A B U R H =>
      cases c
      cases C
      dsimp only at ep ea eb eu ew x y tx ty k v w
      subst_vars
      rfl

theorem Marked.code_injective : Function.Injective Marked.code := by
  intro m n h
  have q : m.coordinates=n.coordinates := by
    funext i
    rw [←value_X m.coordinates,←value_X n.coordinates,←Marked.code,←Marked.code,h]
  obtain ⟨a,b⟩ := m.loop.equal_of_sample n.loop q
  exact physical_unique a b

/-- Normalized extreme rays of the countable rational systems, identifying
identical functionals obtained with different caps. -/
abbrev Atlas := {L : State Key // ∃ R : ℚ, 0<R ∧ Pure R (rows R) L}

def Marked.encode (m : Marked) : Atlas := ⟨m.code,m.loop.encode⟩

theorem onto : Function.Surjective Marked.encode := by
  rintro ⟨L,w⟩
  obtain ⟨b,z,d,h⟩ := (characterizes L).mp w
  exact ⟨d.record,Subtype.ext (d.code_record.trans h.symm)⟩

def dictionary : Marked ≃ Atlas :=
  Equiv.ofBijective Marked.encode
    ⟨fun _ _ h => Marked.code_injective (congrArg Subtype.val h),onto⟩

theorem Marked.smooth (m : Marked) :
    ContDiff ℝ ∞ m.curve.x ∧ ContDiff ℝ ∞ m.curve.y ∧ ContDiff ℝ ∞ m.curve.k := by
  have q : m.loop.record=m := Marked.physical_unique m.loop.original.1 m.loop.original.2
  rw [←q]
  exact ⟨m.loop.space_smooth .x,m.loop.space_smooth .y,m.loop.space_smooth .k⟩

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.Marked.code_injective
#print axioms ClosedSimilarity.ShapeMoments.onto
#print axioms ClosedSimilarity.ShapeMoments.dictionary
#print axioms ClosedSimilarity.ShapeMoments.Marked.smooth
