import SolitonClassification.NearMinimum.SignedUniqueness

/-! # Reflected pure expanders for every sufficiently large half-cycle index -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
namespace Pure
open Ray
variable {L a m q c δ H : ℝ} {n : ℕ}

variable (r : Rect L a m q c δ H n)

def test (t : r.domain) : Controls := fun i =>
  if i=2 then (r.run t).phase (t.val 3)-crest-n*(cycle/2) else r.test t i

theorem test_c (i : Fin 4) : Continuous (fun t => test r t i) := by
  by_cases e : i=2
  · simp only [test,e,if_true]
    have k : Continuous (fun t : r.domain => t.val 3) :=
      (continuous_apply _).comp continuous_subtype_val
    exact ((r.vary.phase k).sub continuous_const).sub continuous_const
  simpa only [test,e,if_false] using r.test_c i

theorem tests (b : H^6*upperMass<n*(cycle/2)) (t : r.domain) (i : Fin 4) (u : i≠0) :
    (t.val i = Rect.left a H i → test r t i < 0) ∧
    (t.val i = r.right i → 0 < test r t i) := by
  by_cases e : i=2
  · subst i
    have v := (r.ready t).clock _ (r.time t)
    have p := pow_pos (r.run t).pos 6
    have l := (lt_div_iff₀ p).mp v.1
    have w := (div_lt_iff₀ p).mp v.2
    change (t.val 2=H → (r.run t).phase (t.val 3)-crest-n*(cycle/2)<0) ∧
      (t.val 2=r.top → 0<(r.run t).phase (t.val 3)-crest-n*(cycle/2))
    constructor
    · intro j
      rw [show (r.run t).R=H from j] at w
      linarith only [w,b]
    intro j
    rw [show (r.run t).R=r.top from j] at l
    linarith only [l,r.high,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) cycle_pos.le]
  simpa only [test,e,if_false] using r.tests t i u

end Pure

end

/-! ## Retain the short initial flight in the half-cycle shooting construction -/

section
namespace Pure
open Ray
variable {L a m q c δ H : ℝ} {n : ℕ}

variable (r : Rect L a m q c δ H n)

theorem solve (b₀ : H^6*upperMass<n*(cycle/2)) : ∃ t : r.domain, ∀ i, i ≠ 0 → test r t i = 0 := by
  classical
  let f : Controls → Controls := fun t => if h : t ∈ r.domain then test r ⟨t,h⟩ else 0
  have e (t) (h : t ∈ r.domain) : f t = test r ⟨t,h⟩ := dif_pos h
  have j := r.d.bench.shoot r.order (0 : Fin 4)
    (continuous_apply 0) (continuous_apply 1) (continuous_apply 2) (by
      intro t p
      obtain ⟨u,v,h,_⟩ := r.inside _ p
      exact ⟨u,v,r.d.large.trans h,r.d.late.trans_le h⟩)
    (fun _ _ d => d) (fun _ _ d => d) f (by
      intro i _
      rw [continuousOn_iff_continuous_domRestrict]
      exact (test_c r i).congr (fun t => by
        change test r t i = f t.val i
        rw [e _ t.property])) (by
      intro t p i b h
      rw [e _ p]
      exact ((tests r b₀ ⟨t,p⟩ i b).1 h).le) (by
      intro t p i b h
      rw [e _ p]
      exact ((tests r b₀ ⟨t,p⟩ i b).2 h).le)
  obtain ⟨t,h,k⟩ := j
  refine ⟨⟨t,h⟩,?_⟩
  rw [e t h] at k
  exact k

structure Branch (L q c : ℝ) where
  z : Run L q c
  n : ℕ
  t : ℝ
  times : t∈Icc leftTime rightTime
  clear : z.Clear rightTime
  range : z.phaseScale t∈Ioo lowerMass upperMass
  angle : z.heading t=π
  cycle_eq : z.phase t=crest+n*(cycle/2)
  horizontal : (z.motion.Y t).re=0
  initial : ∀ s∈Icc 0 (L^3), |z.x.k s|≤1/2
  scale : 10*q*L^4≤1

include r in
theorem matched (b : H^6*upperMass<n*(cycle/2)) :
    ∃ x : Branch L q c, x.n = n := by
  obtain ⟨y,u⟩ := solve r b
  have i := r.time y
  have p := r.ready y
  have e : π-(r.run y).heading (y.val 3)=0 := u 1 (by decide)
  have f : (r.run y).phase (y.val 3)-crest-n*(cycle/2)=0 := u 2 (by decide)
  have g : -((r.run y).motion.Y (y.val 3)).re=0 := u 3 (by decide)
  exact ⟨⟨r.run y,n,y.val 3,i,p.exactPhase,p.clock _ i,(sub_eq_zero.mp e).symm,
    by linarith only [f],neg_eq_zero.mp g,fun _ j =>
      ((r.near y).k _ j).trans r.d.bench.launch.small,r.d.bench.scale⟩,rfl⟩

theorem branches (p : 0<q) (s : q≤1/10^13) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∃ x : Branch 1000 q c, x.n=n := by
  obtain ⟨a,m,b⟩ := prepare (L:=1000) le_rfl p (by linarith only [s]) (by linarith only [s])
  obtain ⟨c,δ,H,d⟩ := b.design
  have j := tendsto_natCast_atTop_atTop.atTop_mul_const (_root_.half_pos cycle_pos)
  refine ⟨c,d.width,?_⟩
  filter_upwards [d.rectangles,j.eventually_gt_atTop (H^6*upperMass)] with n i k
  exact matched i.some k

end Pure

end

/-! ## The other axis after either parity of half cycles -/

section
namespace Pure
open Ray

namespace Branch

variable {L q c : ℝ} (p : Branch L q c)

def half := p.z.time p.t
def length := 2*p.half

theorem half_pos : 0 < p.half := by
  have h := p.z.pos
  have a := left_pos.trans_le p.times.1
  unfold half Run.time
  positivity

theorem crest_zero (n : ℕ) : V (crest+n*(cycle/2))=0 := by
  induction n with
  | zero => simpa using crest_data.2
  | succ n h =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc,(Selected.half_motion _).2,h,neg_zero]

theorem turning : p.z.motion.v p.t=0 := by
  have b := (p.z.exact_oval right_pos p.clear p.t
    ⟨left_pos.le.trans p.times.1,p.times.2⟩).2
  rw [p.cycle_eq,crest_zero] at b
  exact b.symm

theorem turn : p.z.x.θ p.half = π := by
  have d := p.angle
  rw [Run.heading,p.turning,arcsin_zero,add_zero] at d
  exact d

theorem tangent : p.z.x.T p.half = -1 := by
  rw [Shot.T,p.turn]
  exact spin_pi

theorem velocity : p.z.x.v p.half = 0 := by
  have h := p.z.floor_pos.trans (p.clear p.t ⟨left_pos.le.trans p.times.1,p.times.2⟩)
  have j : p.z.motion.J p.t = 0 := (div_eq_zero_iff.mp p.turning).resolve_right h.ne'
  exact (div_eq_zero_iff.mp j).resolve_right (pow_ne_zero 6 p.z.pos.ne')

theorem axis : p.z.x.G p.half = 0 := by
  have v := p.horizontal
  change (p.z.x.X p.half / (p.z.R:ℂ)^3).re = 0 at v
  rw [← Complex.ofReal_pow,Complex.div_ofReal_re,Shot.X,p.tangent] at v
  have y := (div_eq_zero_iff.mp v).resolve_right (pow_ne_zero 3 p.z.pos.ne')
  simpa using y

end Branch

end Pure

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.test_c
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.tests
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.matched
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.branches
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.turn
#print axioms ClosedSimilarity.Limits.NearMinimum.Pure.Branch.axis
