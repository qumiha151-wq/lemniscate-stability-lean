import SolitonClassification.Preparation.Selection

/-! # Adjusting only the constant coefficient -/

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

variable {r : ℝ} {u : E → Space (n+1)}

theorem coefficients [FiniteDimensional ℝ E] (j : Ready n p r) :
    ∃ u : E → Space (n+1),u 0=0 ∧ AnalyticAt ℝ u 0 ∧
      ∀ᶠ x in 𝓝 0, run n p r (x,u x)=0 := by
  obtain ⟨g,a,b,c,_⟩ := implicit_vector j.analytic j.origin j.derivative j.regular
  exact ⟨g,a,b,c⟩

def delta (u : E → Space (n+1)) (z : (E × ℝ) × ℝ) :=
  (z.1.1,u z.1.1 + z.2 • basis 0)

def scalar (p : FormalMultilinearSeries ℝ (E × ℝ) ℝ)
    (r : ℝ) (u : E → Space (n+1)) (z : (E × ℝ) × ℝ) :=
  read (n+1) z.1.2 (run n p r (delta u z))

omit [NormedSpace ℝ E] in
theorem delta_zero (h : u 0=0) : delta u 0=0 := by
  simp [delta,h]

theorem delta_an (b : AnalyticAt ℝ u 0) : AnalyticAt ℝ (delta u) 0 := by
  have l : AnalyticAt ℝ (fun z : (E × ℝ) × ℝ => z.1.1) 0 :=
    (contDiff_fst.comp contDiff_fst).contDiffAt.analyticAt
  have a : AnalyticAt ℝ (fun z : (E × ℝ) × ℝ => u z.1.1) 0 := b.comp (f:=fun z : (E × ℝ) × ℝ => z.1.1) (x:=0) l
  exact l.prod (a.add (contDiff_snd.contDiffAt.analyticAt.smul analyticAt_const))

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {p : FormalMultilinearSeries ℝ (E × ℝ) ℝ} {f : E × ℝ → ℝ}

variable {r : ℝ} {u : E → Space (n+1)}

theorem scalar_an (h : u 0=0) (b : AnalyticAt ℝ u 0) (j : Ready n p r) :
    AnalyticAt ℝ (scalar p r u) 0 := by
  have w : AnalyticAt ℝ (run n p r) (delta u 0) := by rw [delta_zero h];exact j.analytic
  have y := w.comp (delta_an b)
  have l : ContDiff ℝ ω (fun z : (E × ℝ) × ℝ => read (n+1) z.1.2) :=
    (read_smooth _).comp (contDiff_snd.comp contDiff_fst)
  exact (l.contDiffAt.clm_apply y.contDiffAt).analyticAt

theorem scalar_vanish (e : ∀ᶠ x in 𝓝 0,run n p r (x,u x)=0) :
    ∀ᶠ y : E × ℝ in 𝓝 0,scalar p r u (y,0)=0 := by
  filter_upwards [(continuous_fst.tendsto (0:E × ℝ)).eventually e] with y hy
  simp [scalar,delta,hy]

theorem scalar_rate (h : u 0=0) (j : Ready n p r) :
    HasDerivAt (fun t => scalar p r u (0,t)) (read (n+1) 0 (slope n p r (basis 0))) 0 := by
  simpa only [scalar,delta,Prod.fst_zero,Prod.snd_zero,h,zero_add] using
    directed_deriv j.derivative (read (n+1) 0) (basis 0)

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {p : FormalMultilinearSeries ℝ (E × ℝ) ℝ} {f : E × ℝ → ℝ}

variable {r : ℝ} {u : E → Space (n+1)}

def shifted (u : E → Space (n+1)) (y : E × ℝ) := (y,remainder (u y.1) y.2)

omit [NormedSpace ℝ E] in
theorem shifted_zero (h : u 0=0) : shifted u 0=0 := by
  simp [shifted,remainder,h]

theorem shifted_an (b : AnalyticAt ℝ u 0) : AnalyticAt ℝ (shifted u) 0 := by
  have a : AnalyticAt ℝ (u ∘ Prod.fst) (0:E × ℝ) :=
    b.comp (f:=Prod.fst) (x:=(0:E × ℝ)) contDiff_fst.contDiffAt.analyticAt
  have t : AnalyticAt ℝ (fun y : E × ℝ => y.2^(n+1)) 0 :=
    (contDiff_snd.pow _).contDiffAt.analyticAt
  exact analyticAt_id.prod (t.sub
    (((read_smooth _).comp contDiff_snd).contDiffAt.clm_apply a.contDiffAt).analyticAt)

theorem shifted_read {y : E × ℝ} (e : good p (basis 0) (place r (delta u (shifted u y))))
    (z : represents f p (y.1,r*y.2)) :
    scalar p r u (shifted u y) = f (y.1,r*y.2) :=
  read_value (L:=read (n+1) y.2) (by simp [on_basis])
    (fun v => scaled_read (u y.1) v _ _) e z

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {p : FormalMultilinearSeries ℝ (E × ℝ) ℝ} {f : E × ℝ → ℝ}

variable {r : ℝ} {u : E → Space (n+1)}

theorem evaluation (w : HasFPowerSeriesAt f p 0) (h : u 0=0)
    (b : AnalyticAt ℝ u 0) (j : Ready n p r) :
    ∀ᶠ y : E × ℝ in 𝓝 0,scalar p r u (shifted u y)=f (y.1,r*y.2) := by
  have d : Tendsto (delta u) (𝓝 0) (𝓝 0) := by
    simpa only [delta_zero h] using (delta_an b).continuousAt.tendsto
  have e : Tendsto (shifted u) (𝓝 0) (𝓝 0) := by
    simpa only [shifted_zero h] using (shifted_an b).continuousAt.tendsto
  have l : Tendsto (fun y : E × ℝ => (y.1,r*y.2)) (𝓝 0) (𝓝 0) :=
    continuous_fst.continuousAt.tendsto.prodMk_nhds (by
      have L := (continuous_const (y:=r) |>.mul continuous_snd).tendsto (0:E × ℝ)
      simp at L;exact L)
  filter_upwards [e.eventually (d.eventually j.near),l.eventually (original w)] with y a t
  exact shifted_read a t

end ClosedSimilarity.Preparation

namespace ClosedSimilarity.Preparation

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {p : FormalMultilinearSeries ℝ (E × ℝ) ℝ} {f : E × ℝ → ℝ}

variable {r : ℝ} {u : E → Space (n+1)}

theorem extract_unit (w : HasFPowerSeriesAt f p 0) (h : u 0=0)
    (b : AnalyticAt ℝ u 0) (j : Ready n p r)
    (e : ∀ᶠ x in 𝓝 0,run n p r (x,u x)=0) :
    ∃ G : E × ℝ → ℝ,AnalyticAt ℝ G 0 ∧ G 0≠0 ∧
      ∀ᶠ y : E × ℝ in 𝓝 0,f (y.1,r*y.2)=remainder (u y.1) y.2 * G y := by
  obtain ⟨g,a,c,l⟩ := divide_coordinate
    (scalar_an h b j) (scalar_vanish e) (scalar_rate h j)
  have d : AnalyticAt ℝ g (shifted u 0) := by rw [shifted_zero h];exact a
  refine ⟨g ∘ shifted u,d.comp (shifted_an b),?_,?_⟩
  · rw [Function.comp_apply,shifted_zero h,c];exact j.nonzero
  · have m := (shifted_an b).continuousAt.tendsto
    rw [shifted_zero h] at m
    filter_upwards [evaluation w h b j,m.eventually l] with y q t
    rw [←q,t];rfl

end ClosedSimilarity.Preparation

#print axioms ClosedSimilarity.Preparation.coefficients
#print axioms ClosedSimilarity.Preparation.delta_an
#print axioms ClosedSimilarity.Preparation.scalar_an
#print axioms ClosedSimilarity.Preparation.scalar_vanish
#print axioms ClosedSimilarity.Preparation.scalar_rate
#print axioms ClosedSimilarity.Preparation.shifted_an
#print axioms ClosedSimilarity.Preparation.shifted_read
#print axioms ClosedSimilarity.Preparation.evaluation
#print axioms ClosedSimilarity.Preparation.extract_unit
