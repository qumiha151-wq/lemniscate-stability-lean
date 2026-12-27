import SolitonClassification.Moduli.Theorem

/-! # A finite union of closed intervals at each energy cap -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation.PitchSet

section
open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

variable {p : Signature} {B b : ℝ} {m n : Marked}

def samples := {p | Canonical p ∧ ¬ equilibrium p}
def data (B : ℝ) := sublevel samples (2*B)
def readPitch (p : Signature) := p 1

/-- Normalized expanding closed traversals. The zero pitch is allowed. -/
def spectrum (B : ℝ) := {b : ℝ | ∃ m : Marked,m.dil=1 ∧ ¬m.FlatBend ∧
    bendingAction m.curve≤2*B ∧ m.rot=b}

theorem consistent (i : m.dil=1) (j : n.dil=1) (e : Similar m n) (z : ¬n.FlatBend) :
    ¬m.FlatBend ∧ m.rot=n.rot := by
  obtain ⟨s,d,u,_,h⟩ := e
  have f : ¬m.FlatBend := by
    intro k
    exact z fun t => by rw [h t,h 0,k (old s d t),k (old s d 0)]
  have r : (m.shift s u).curve.k=n.curve.k := funext fun t => (h t).symm
  have a := common_scale r
  have c := Marked.same_motion r a
    (Marked.scaled_reduced s u (fun k => (f k).elim)) (fun k => (z k).elim)
  change m.dil/d^4=n.dil at a
  change m.rot/d^4=n.rot ∧ _ at c
  rw [i,j] at a
  have b : d^4=1 := (div_eq_one_iff_eq (pow_ne_zero _ u.ne')).mp a |>.symm
  rw [b,div_one] at c
  exact ⟨f,c.1⟩

theorem realize {p : Signature} (h : p∈moving) (v : action p≤2*B) :
    readPitch p ∈ spectrum B := by
  obtain ⟨m,i,rfl⟩ := realizes h.1.1 h.1.2
  refine ⟨m,i.scale,mt (equilibrium_iff i).mpr h.2,?_,rfl⟩
  rwa [←action_intrinsic h.1 ((normalized_iff i).mpr (Similar.refl m))]

theorem spectrum_eq (B : ℝ) : spectrum B=readPitch '' data B := by
  apply Set.Subset.antisymm
  · rintro b ⟨n,j,z,k,rfl⟩
    obtain ⟨p,⟨l,d⟩,_⟩ := (all_shapes n.curve).mp (Images.marked_flow n)
    have v := (action_intrinsic (p:=p) (c:=n.curve) ⟨l.1,l.2.1⟩ d).trans_le k
    obtain ⟨m,i,rfl⟩ := realizes l.1 l.2.1
    have q := consistent i.scale j ((normalized_iff i).mp d) z
    exact ⟨_,⟨⟨l,mt (equilibrium_iff i).mp q.1⟩,v⟩,q.2⟩
  rintro _ ⟨p,⟨⟨h,i⟩,v⟩,rfl⟩
  exact realize (p:=p) ⟨⟨h.1,h.2.1⟩,i⟩ v

theorem sample_tests : Admissible samples := by
  apply directed_tests.restrict
  intro q
  have f (i : Fin 5) : ContDiff ℝ ω (fun p : Signature => p i) := contDiff_apply _ _ _
  exact ((Decides.equal (f 4) (((f 2).pow 3).div_const 2).neg).and
    ((Decides.equal (f 1) ((f 2).mul (f 3))).and
      (Decides.equal ((f 2).pow 4) contDiff_const))).neg

theorem tiles (B : ℝ) : Tiles (Box 4) (data B) := sample_tests.tile_sublevel _

end

/-! ## The spectrum at fixed energy cap is a finite union of compact intervals -/

section
open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

theorem continuous_pitch : Continuous readPitch := continuous_apply _

theorem compact (B : ℝ) : IsCompact (spectrum B) := by
  have sub : ∀ p∈data B,Canonical p ∧ p 0≤2*B+1 :=
    fun _ e => ⟨e.1.1,(length_estimate e.1.1).trans (add_le_add_left e.2 _)⟩
  have k := ((band_bounded (2*B+1)).subset (show data B ⊆ {p | Canonical p ∧ p 0≤2*B+1}
    from fun _ h => sub _ h)).isCompact_closure
  suffices u : spectrum B=readPitch '' closure (data B) from
    u.symm ▸ k.image continuous_pitch
  apply Set.Subset.antisymm
  · rw [spectrum_eq];exact image_mono subset_closure
  rintro _ ⟨p,i,rfl⟩
  have a : closure (data B) ⊆ {q | action q≤2*B} :=
    closure_minimal (fun _ e => e.2) (isClosed_le action_analytic.continuous continuous_const)
  exact realize (moving_limit i sub (fun _ h => h.1.2)) (a i)

theorem closed_intervals (B : ℝ) :
    ∃ (ι : Type) (_ : Finite ι) (l r : ι → ℝ),
      (∀ i,l i≤r i) ∧ spectrum B=⋃ i,Icc (l i) (r i) := by
  have k := compact B
  obtain ⟨ι,d,A,h,v,_⟩ := tiles B
  let K (i : ι) := closure (readPitch '' A i)
  have m (i : ι) : readPitch '' A i ⊆ spectrum B := by
    rw [spectrum_eq];exact image_mono fun p e => (v p).mpr ⟨i,e⟩
  have q (i : ι) : K i ⊆ spectrum B := closure_minimal (m i) k.isClosed
  have u (i : ι) := (k.closure_of_subset (m i)).isLeast_sInf
    (((h i).nonempty.image readPitch).mono subset_closure)
  have w (i : ι) := (k.closure_of_subset (m i)).isGreatest_sSup
    (((h i).nonempty.image readPitch).mono subset_closure)
  have e (i : ι) : Icc (sInf (K i)) (sSup (K i))=K i :=
    le_antisymm (((h i).connected.image readPitch continuous_pitch.continuousOn).closure.ordConnected.out
      (u i).1 (w i).1) fun _ t => ⟨(u i).2 t,(w i).2 t⟩
  refine ⟨ι,d,fun i => sInf (K i),fun i => sSup (K i),fun i => (u i).2 (w i).1,?_⟩
  simp only [e]
  refine le_antisymm ?_ (iUnion_subset q)
  rw [spectrum_eq]
  rintro x ⟨p,j,rfl⟩
  obtain ⟨i,b⟩ := (v p).mp j
  exact mem_iUnion.mpr ⟨i,subset_closure ⟨p,b,rfl⟩⟩

end

end ClosedSimilarity.Preparation.PitchSet

#print axioms ClosedSimilarity.Preparation.PitchSet.spectrum_eq
#print axioms ClosedSimilarity.Preparation.PitchSet.sample_tests
#print axioms ClosedSimilarity.Preparation.PitchSet.compact
#print axioms ClosedSimilarity.Preparation.PitchSet.closed_intervals
