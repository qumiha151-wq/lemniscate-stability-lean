import SolitonClassification.ArcReturn

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {p : Signature} {m : Marked}

def periodTravel (p : Signature) (t : ℝ) := route p (t*p 0)

theorem record_loop (l : 0<p 0) (e : residualSq p=0) :
    Loop (coeff p) (periodTravel p) := by
  refine ⟨l,fun t => ?_,fun _ => route_unit _ _,fun i t => ?_⟩
  · unfold periodTravel
    rw [add_mul,one_mul]
    exact (periodic_iff p).mp e _
  · have d := hasDerivAt_pi.mp (route_rate p (t*p 0)) i
    apply (d.comp (h:=fun s => s*p 0) t ((hasDerivAt_id' t).mul_const (p 0))).congr_deriv
    rw [one_mul]
    rfl

theorem realizes (l : 0<p 0) (e : residualSq p=0) :
    ∃ m : Marked, m.Anchored ∧ m.signature=p := by
  let h := record_loop l e
  have st : h.record.physical 0=initial p := by
    have a := congrFun h.original.2 0
    simpa only [Marked.travel,periodTravel,zero_mul,route_zero] using a
  have k : h.record.curve.k 0=p 2 := congrFun st .k
  refine ⟨h.record, ⟨rfl,congrFun st .x,congrFun st .y,congrFun st .tx,
    congrFun st .ty,congrFun st .v⟩,?_⟩
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact k
  · rfl
  · rfl

theorem from_anchor (h : m.Anchored) :
    route m.signature=m.physical := by
  have a : coeff m.signature=m.data := by
    funext i
    cases i <;> simp [coeff,Marked.data,Marked.signature,h.scale]
  have q : initial m.signature=m.physical 0 := by
    funext i
    cases i <;> simp [initial,Marked.physical,h.x,h.y,h.tx,h.ty,h.stationary,Marked.signature]
  rw [route,a,q]
  exact sole (fun t => hasDerivAt_pi.mpr fun i => m.system i t)

theorem from_anchor_closed (h : m.Anchored) : residualSq m.signature=0 := by
  rw [periodic_iff,from_anchor h]
  intro t
  funext i
  change m.physical (t + m.curve.period) i=m.physical t i
  cases i <;> simp only [Marked.physical,m.curve.periodic_x t,m.curve.periodic_y t,
    m.curve.periodic_tx t,m.curve.periodic_ty t,m.curve.periodic_k t,m.curve.periodic_v t]

theorem anchored_iff (p : Signature) :
    0<p 0 ∧ residualSq p=0 ↔ ∃! m : Marked, m.Anchored ∧ m.signature=p := by
  constructor
  · rintro ⟨l,e⟩
    obtain ⟨m,h,rfl⟩ := realizes l e
    exact ⟨m,⟨h,rfl⟩,fun _ q => q.1.unique h q.2⟩
  · intro w
    obtain ⟨m,h,rfl⟩ := w.exists
    exact ⟨m.curve.period_pos,from_anchor_closed h⟩

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.realizes
#print axioms ClosedSimilarity.ShapeMoments.Shooting.from_anchor
#print axioms ClosedSimilarity.ShapeMoments.Shooting.anchored_iff
