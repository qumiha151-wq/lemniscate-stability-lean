import SolitonClassification.Preparation.Unit

/-! # Analytic division using a two by two matrix -/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {p : FormalMultilinearSeries ℝ (E × ℝ) ℝ} {f : E × ℝ → ℝ}

theorem open_good [CompleteSpace V] (e : V) (h : 0<p.radius) :
    ∀ᶠ z in 𝓝 0, AnalyticAt ℝ (value p e) z ∧ ∀ᶠ w in 𝓝 z,good p e w :=
  (value_an e h).eventually_analyticAt.and (near_good e h).eventually_nhds

theorem small {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 0,P t) :
    ∃ t : ℝ, 0<t ∧ P t :=
  (eventually_mem_nhdsWithin.and (h.filter_mono nhdsWithin_le_nhds) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,t∈Ioi 0 ∧ P t).exists

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

abbrev Two := ℝ × ℝ

def seed : Two := (1,0)
def left : Two →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
def right : Two →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Two left eigenvectors, one at zero and one at the variable argument. -/
def pairMatrix (r t : ℝ) : Op Two := (t • left).prod (r • left)

theorem pair_smooth : ContDiff ℝ ω (fun z : Two => pairMatrix z.1 z.2) := by
  let a : Op Two := left.prod 0
  let b : Op Two := (0 : Two →L[ℝ] ℝ).prod left
  have h : (fun z : Two => pairMatrix z.1 z.2) =
      (fun z => z.2 • a+z.1 • b) := by
    funext z;ext <;> simp [a,b,pairMatrix]
  rw [h];fun_prop

theorem pair_zero : pairMatrix 0 0=0 := by ext <;> simp [pairMatrix]

theorem left_rule (r t : ℝ) (v : Two) :
    left (pairMatrix r t v)=t * left v := rfl

theorem right_rule {r : ℝ} (a : 0<r) (t : ℝ) (v : Two) :
    (left-(t/r) • right) (pairMatrix r t v)=0 * (left-(t/r) • right) v := by
  change t*v.1-t/r*(r*v.1) = 0 * _
  rw [zero_mul,←mul_assoc,div_mul_cancel₀ _ a.ne',sub_self]

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {p : FormalMultilinearSeries ℝ (E × ℝ) ℝ} {f : E × ℝ → ℝ}

theorem two_readouts {x : E} {r t : ℝ} (a : 0<r)
    (h : good p seed (x,pairMatrix r t))
    (u : represents f p (x,t)) (v : represents f p (x,0)) :
    f (x,t) - f (x,0) = t * ((value p seed (x,pairMatrix r t)).2 / r) := by
  have y := read_value (L:=left) rfl (left_rule r t) h u
  have w := read_value (L:=left-(t/r) • right) (by simp [left,right,seed])
    (right_rule a t) h v
  rw [←y,←w]
  let W := value p seed (x,pairMatrix r t)
  change W.1 - (W.1-t/r*W.2) = t*(W.2/r)
  rw [sub_sub_cancel]
  ring

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {p : FormalMultilinearSeries ℝ (E × ℝ) ℝ} {f : E × ℝ → ℝ}

/-- Analytic division by one coordinate, proved by a real triangular matrix. -/
theorem difference (h : AnalyticAt ℝ f 0) :
    ∃ g : E × ℝ → ℝ,AnalyticAt ℝ g 0 ∧
      ∀ᶠ z in 𝓝 0,f z-f (z.1,0)=z.2*g z := by
  obtain ⟨p,b⟩ := h
  have k : Tendsto (fun r : ℝ => ((0:E),pairMatrix r 0)) (𝓝 0) (𝓝 0) := by
    have l : Continuous (fun r : ℝ => pairMatrix r 0) :=
      pair_smooth.continuous.comp (continuous_id.prodMk continuous_const)
    have e := (continuous_const (y:=(0:E)) |>.prodMk l).tendsto 0
    simp only [pair_zero] at e;exact e
  obtain ⟨r,a,e,j⟩ := small (k.eventually (open_good seed b.radius_pos))
  let u (z : E × ℝ) := (z.1,pairMatrix r z.2)
  have l : ContDiff ℝ ω u := contDiff_fst.prodMk
    (pair_smooth.comp (contDiff_const.prodMk contDiff_snd))
  have y : AnalyticAt ℝ (value p seed ∘ u) 0 := e.comp (f:=u) (x:=0) l.contDiffAt.analyticAt
  refine ⟨fun z => (value p seed (u z)).2/r,?_,?_⟩
  · exact (contDiff_snd.contDiffAt.analyticAt.comp y).div analyticAt_const a.ne'
  · have q : Tendsto (fun z : E × ℝ => (z.1,(0:ℝ))) (𝓝 0) (𝓝 0) :=
      (continuous_fst.prodMk continuous_const).tendsto _
    filter_upwards [l.continuous.continuousAt.eventually j,original b,q.eventually (original b)]
      with z w m n
    exact two_readouts a w m n

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {p : FormalMultilinearSeries ℝ (E × ℝ) ℝ} {f : E × ℝ → ℝ}

theorem divide_coordinate (h : AnalyticAt ℝ f 0) (z : ∀ᶠ x in 𝓝 0,f (x,0)=0)
    {a : ℝ} (v : HasDerivAt (fun t => f (0,t)) a (0:ℝ)) :
    ∃ g : E × ℝ → ℝ,AnalyticAt ℝ g 0 ∧ g 0=a ∧ ∀ᶠ y in 𝓝 0,f y=y.2*g y := by
  obtain ⟨g,w,j⟩ := difference h
  have r : ∀ᶠ y in 𝓝 0,f y=y.2*g y := by
    filter_upwards [j,(continuous_fst.tendsto (0:E × ℝ)).eventually z] with y e k
    simpa only [k,sub_zero] using e
  refine ⟨g,w,?_,r⟩
  have m : HasDerivAt (fun t => g (0,t)) (deriv (fun t => g (0,t)) 0) 0 :=
    (w.differentiableAt.comp (0:ℝ)
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) (0:E) (0:ℝ)).differentiableAt).hasDerivAt
  have eq : (fun t => f (0,t)) =ᶠ[𝓝 (0:ℝ)] (fun t => t*g (0,t)) :=
    ((continuous_const (y:=(0:E))).prodMk continuous_id).continuousAt.eventually r
  have q := ((hasDerivAt_id' (0:ℝ)).mul m).unique (v.congr_of_eventuallyEq eq.symm)
  simp only [one_mul,zero_mul,add_zero] at q;exact q

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.open_good
#print axioms ClosedSimilarity.Preparation.small
#print axioms ClosedSimilarity.Preparation.pair_smooth
#print axioms ClosedSimilarity.Preparation.left_rule
#print axioms ClosedSimilarity.Preparation.right_rule
#print axioms ClosedSimilarity.Preparation.two_readouts
#print axioms ClosedSimilarity.Preparation.difference
#print axioms ClosedSimilarity.Preparation.divide_coordinate
