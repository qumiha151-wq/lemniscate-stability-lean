import SolitonClassification.SimpleRootGraph
import SolitonClassification.RootProjection
import SolitonClassification.FiniteMonodromyClassification

noncomputable section
open Complex Set Filter Topology
open scoped Topology
set_option backward.isDefEq.respectTransparency false
namespace ClosedSimilarity.AlgebraicRoot
open CurvatureContinuation MeromorphicCurvature

/-- Complex analytic data on the complement of the isolated singular parameters. -/
structure RegularRootEquation (B : Set ℂ) (F : ℂ × ℂ → ℂ) : Prop where
  analytic : ∀ z ∉ B, ∀w, AnalyticAt ℂ F (z,w)
  simple : ∀ z ∉ B, ∀w, F (z,w)=0 → deriv (fun v=>F (z,v)) w ≠ 0
  finite : ∀ z ∉ B, {w | F (z,w)=0}.Finite
  bounds : ∀ z ∉ B, ∃ M : ℝ, 0≤M ∧ ∀ᶠ y in 𝓝 z, ∀w, F (y,w)=0 → ‖w‖≤M

abbrev ordinaryEquation (B : Set ℂ) (F : ℂ × ℂ → ℂ) (v : (Bᶜ : Set ℂ) × ℂ) : ℂ :=
  F (v.1,v.2)

abbrev sheetValue {B : Set ℂ} {F : ℂ × ℂ → ℂ} (e : RootSpace (ordinaryEquation B F)) : ℂ := e.1.2

abbrev baseValue {B : Set ℂ} {F : ℂ × ℂ → ℂ} (e : RootSpace (ordinaryEquation B F)) : ℂ := e.1.1.val

theorem rootCoverData {B : Set ℂ} {F : ℂ × ℂ → ℂ} (reg : RegularRootEquation B F) :
    let H := ordinaryEquation B F
    IsCoveringMap (projection H) ∧
    (∀z : ℂ, ((fun e : RootSpace H => baseValue e) ⁻¹' {z}).Finite) ∧
    ∀ e : RootSpace H, ∃g : ℂ → ℂ, AnalyticAt ℂ g (baseValue e) ∧
      (sheetValue =ᶠ[𝓝 e] fun h=>g (baseValue h)) ∧
      (∀ᶠ v in 𝓝 (baseValue e,sheetValue e), F v=0 ↔ g v.1=v.2) := by
  let H := ordinaryEquation B F
  let embed := fun v : (Bᶜ : Set ℂ) × ℂ => ((v.1:ℂ),v.2)
  have ce : Continuous embed := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have cont : Continuous H := continuous_iff_continuousAt.mpr fun v =>
    ContinuousAt.comp (g:=F) (f:=embed) (reg.analytic v.1 v.1.2 v.2).continuousAt (ce.continuousAt (x:=v))
  have chart (e : RootSpace H) := simple_root_graph (reg.analytic e.1.1 e.1.1.2 e.1.2) e.2
    (simple_vertical_derivative (reg.analytic e.1.1 e.1.1.2 e.1.2) (reg.simple e.1.1 e.1.1.2 e.1.2 e.2))
  have fibers (z : ℂ) : ((fun e : RootSpace H => baseValue e) ⁻¹' {z}).Finite := by
    by_cases bad : z∈B
    · apply Set.finite_empty.subset
      intro e he
      exact (e.1.1.2 (show (e.1.1 : ℂ) ∈ B from (show (e.1.1:ℂ)=z from he) ▸ bad)).elim
    · apply Set.Finite.of_finite_image (f:=fun e : RootSpace H=>e.1.2)
      · apply (reg.finite z bad).subset
        rintro w ⟨e,he,rfl⟩
        have h : (e.1.1:ℂ)=z := he
        exact h ▸ e.2
      · intro e he q hq same
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          exact (show (e.1.1:ℂ)=z from he).trans (show (q.1.1:ℂ)=z from hq).symm
        · exact same
  refine ⟨projection_covering cont ?_ ?_ ?_,fibers,?_⟩
  · intro x
    obtain ⟨M,pos,h⟩:=reg.bounds x x.2
    exact ⟨M,pos,(continuous_subtype_val.continuousAt (x:=x)).tendsto.eventually h⟩
  · intro x
    exact (fibers x).subset (fun e he=>congrArg Subtype.val (show projection H e=x from he))
  · intro e
    obtain ⟨g,an,val,zero,graph⟩:=chart e
    refine ⟨fun x=>g (x:ℂ),val,?_,ce.continuousAt.tendsto.eventually graph⟩
    have ng := (continuous_subtype_val.continuousAt (x:=e.1.1)).tendsto.eventually (an.eventually_analyticAt.and zero)
    exact ng.mono (fun x h=>⟨h.1.continuousAt.comp continuous_subtype_val.continuousAt,h.2⟩)
  · intro e
    obtain ⟨g,an,_,_,graph⟩:=chart e
    refine ⟨g,an,?_,graph⟩
    have ng := ((ce.comp continuous_subtype_val).continuousAt (x:=e)).tendsto.eventually graph
    exact ng.mono (fun q h=>(h.mp q.2).symm)

/-- The only physical input concerning the equation is that it vanishes along
the real curvature near one ordinary real parameter. -/
theorem real_trace_of_regular_equation {a b L : ℝ} (P : PeriodicSupportProfile a b L) (hL : 0<L)
    {B : Set ℂ} (closed : IsClosed B)
    (discrete : ∀x∈B,∃r:ℝ,0<r ∧ ∀z∈Metric.ball x r,z≠x → z∉B)
    {F : ℂ × ℂ → ℂ} (reg : RegularRootEquation B F) {t : ℝ} (good : (t:ℂ)∉B)
    (seed : ∀ᶠ (s : ℝ) in 𝓝 t,F ((s:ℂ),(P.k s:ℂ))=0) : GlobalMeromorphicTrace P.k := by
  let H := ordinaryEquation B F
  let e : RootSpace H := ⟨(⟨t,good⟩,P.k t),seed.self_of_nhds⟩
  obtain ⟨cov,fin,charts⟩:=rootCoverData reg
  obtain ⟨g,an,read,graph⟩:=charts e
  have kcont := (ComplexStress.physical_real_analytic P (ComplexStress.stress_uniform_existence a b) t).continuousAt
  have arg : Tendsto (fun s : ℝ=>((s:ℂ),(P.k s:ℂ))) (𝓝 t) (𝓝 ((t:ℂ),(P.k t:ℂ))) :=
    (Complex.continuous_ofReal.continuousAt.prodMk kcont).tendsto
  have matchR := (arg.eventually graph).and seed
  apply global_trace_from_finite_winding P hL closed cov sheetValue e
    (finiteLocalWinding_of_finite_fibers discrete fin e) (fun q _=>by
      obtain ⟨f,anf,readf,_⟩:=charts q
      exact ⟨f,anf.meromorphicNFAt,readf⟩) rfl an.meromorphicNFAt read
  exact matchR.mono (fun _ h=>h.1.mp h.2)

end ClosedSimilarity.AlgebraicRoot
#print axioms ClosedSimilarity.AlgebraicRoot.real_trace_of_regular_equation
