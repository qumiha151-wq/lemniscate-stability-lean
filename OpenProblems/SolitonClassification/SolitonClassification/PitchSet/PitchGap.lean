import SolitonClassification.PitchSet.PitchSpectrum
import SolitonClassification.PeriodicRotationPitch

/-! # Uniform variational gaps on normalized closed profiles -/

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

theorem cap_compact (B : ℝ) :
    IsCompact (closure (data B)) ∧
    ∀ p∈closure (data B),p∈moving ∧ action p≤2*B := by
  have sub : ∀ p∈data B,Canonical p ∧ p 0≤2*B+1 :=
    fun _ e => ⟨e.1.1,(length_estimate e.1.1).trans (add_le_add_left e.2 _)⟩
  have k := ((band_bounded (2*B+1)).subset (show data B ⊆ {p | Canonical p ∧ p 0≤2*B+1}
    from fun _ h => sub _ h)).isCompact_closure
  have a : closure (data B) ⊆ {q | action q≤2*B} :=
    closure_minimal (fun _ e => e.2) (isClosed_le action_analytic.continuous continuous_const)
  exact ⟨k,fun _ i => ⟨moving_limit i sub (fun _ h => h.1.2),a i⟩⟩

def excess (p : Signature) := action p/2-total p^2/2-8*readPitch p^2

theorem excess_pos (h : p∈moving) : 0<excess p := by
  obtain ⟨m,i,rfl⟩ := realizes h.1.1 h.1.2
  have n := mt (equilibrium_iff i).mpr h.2
  obtain ⟨g,c⟩ := m.curve.exists_centered_profile_with_curvature m.dil m.rot m.vx m.vy m.fits
  have v : ¬∃ d,∀ s,g.k s=d := by
    rintro ⟨d,j⟩
    exact n fun t => by rw [←c,j,j]
  obtain ⟨a,l⟩ := m.curve.lowBendingCurve.curvature_turns_integer
  change (∫ s in (0:ℝ)..m.curve.period,m.curve.k s)=_ at l
  have t : total m.signature=a*(2*Real.pi) := by
    unfold total
    rw [from_anchor i];exact l
  have k := g.turning_pitch_energy_lt m.curve.period_pos v a (by
    simp only [c];rw [l,mul_comm])
  rw [show m.rot/m.dil=m.rot by rw [i.scale,div_one]] at k
  unfold excess
  rw [t,action_intrinsic h.1 ((normalized_iff i).mpr (Similar.refl m))]
  change 0<m.curve.period*(∫ s in (0:ℝ)..m.curve.period,m.curve.k s^2)/2-
    (a*(2*Real.pi))^2/2-8*m.rot^2
  unfold PeriodicSupportProfile.bending at k
  simp only [c] at k
  linarith only [k]

theorem cap_gap (B : ℝ) : ∃ d : ℝ,0<d ∧ ∀ p∈data B,d≤excess p := by
  by_cases u : (data B).Nonempty
  · have c : Continuous excess :=
      ((action_analytic.continuous.div_const _).sub ((total_continuous.pow 2).div_const _)).sub
        (continuous_const.mul (continuous_pitch.pow 2))
    obtain ⟨p,h,w⟩ := (cap_compact B).1.exists_isMinOn (u.mono subset_closure) c.continuousOn
    exact ⟨_,excess_pos ((cap_compact B).2 p h).1,fun _ l => w (subset_closure l)⟩
  exact ⟨1,zero_lt_one,fun _ a => (u ⟨_,a⟩).elim⟩

end

/-! ## Transfer of total curvature and the two uniform gaps -/

section
open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.Families

variable {p : Signature} {B b : ℝ} {m n : Marked}

def bend (m : Marked) := ∫ s in (0:ℝ)..m.curve.period,m.curve.k s

theorem turn_same (i : m.Anchored) (j : n.dil=1) (e : Similar m n) :
    total m.signature=bend n := by
  obtain ⟨s,d,u,l,h⟩ := e
  have r : (m.shift s u).curve.k=n.curve.k := funext fun t => (h t).symm
  have a := common_scale r
  change m.dil/d^4=n.dil at a
  rw [i.scale,j] at a
  have b : d^4=1 := (div_eq_one_iff_eq (pow_ne_zero _ u.ne')).mp a |>.symm
  have v : d=1 := (pow_left_inj₀ u.le zero_le_one (by decide : (4:ℕ)≠0)).mp
    (by rw [b,one_pow])
  subst d
  simp only [old,div_one,one_mul] at l h
  have k : n.curve.k=fun t => m.curve.k (s+t) := funext h
  unfold bend total
  rw [from_anchor i,k,l,intervalIntegral.integral_comp_add_left,add_zero,
    m.curve.periodic_k.intervalIntegral_add_eq s 0,zero_add]
  rfl

theorem representative (j : n.dil=1) (z : ¬n.FlatBend) (k : bendingAction n.curve≤2*B) :
    ∃ p∈data B,readPitch p=n.rot ∧ total p=bend n ∧ action p=bendingAction n.curve := by
  obtain ⟨p,⟨l,d⟩,_⟩ := (all_shapes n.curve).mp (Images.marked_flow n)
  have v := action_intrinsic (p:=p) (c:=n.curve) ⟨l.1,l.2.1⟩ d
  obtain ⟨m,i,rfl⟩ := realizes l.1 l.2.1
  have g := (normalized_iff i).mp d
  have q := consistent i.scale j g z
  exact ⟨_,⟨⟨l,mt (equilibrium_iff i).mp q.1⟩,v.trans_le k⟩,q.2,turn_same i j g,v⟩

theorem uniform_gap (B : ℝ) :
    ∃ d : ℝ,0<d ∧ ∀ n : Marked,n.dil=1 → ¬n.FlatBend → bendingAction n.curve≤2*B →
      ∀ a : ℤ,bend n=a*(2*Real.pi) →
        d≤bendingAction n.curve/2-2*Real.pi^2*(a:ℝ)^2-8*n.rot^2 := by
  obtain ⟨d,u,w⟩ := cap_gap B
  refine ⟨d,u,?_⟩
  intro n j z k a t
  obtain ⟨p,h,r,m,l⟩ := representative j z k
  have q := w p h
  rw [excess,r,m,t,l] at q
  linarith only [q]

theorem fixed_turn_gap (a : ℤ) :
    ∃ d : ℝ,0<d ∧ ∀ n : Marked,n.dil=1 → ¬n.FlatBend → bend n=a*(2*Real.pi) →
        2*Real.pi^2*(a:ℝ)^2+d≤bendingAction n.curve/2 := by
  obtain ⟨d,u,w⟩ := uniform_gap (2*Real.pi^2*(a:ℝ)^2+1)
  refine ⟨min d 1,lt_min u zero_lt_one,?_⟩
  intro n j z k
  by_cases h : bendingAction n.curve≤2*(2*Real.pi^2*(a:ℝ)^2+1)
  · linarith only [min_le_left d (1:ℝ),w n j z h a k,sq_nonneg n.rot]
  linarith only [min_le_right d (1:ℝ),h]

end

end ClosedSimilarity.Preparation.PitchSet

#print axioms ClosedSimilarity.Preparation.PitchSet.cap_compact
#print axioms ClosedSimilarity.Preparation.PitchSet.excess_pos
#print axioms ClosedSimilarity.Preparation.PitchSet.cap_gap
#print axioms ClosedSimilarity.Preparation.PitchSet.uniform_gap
#print axioms ClosedSimilarity.Preparation.PitchSet.fixed_turn_gap
