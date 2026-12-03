import SolitonClassification.AnalyticStressReference

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ClosedSimilarity.IntrinsicRecognition
open ScalarReconstruction

/-- The same two rates extend through a boundary of the agreement set. -/
theorem general_boundary_rate_law {k : ℝ→ℝ} {a b s s₀ : ℝ} (hk : ContDiff ℝ ∞ k)
    (u : StressReference a b) (anchor : minor (firstColumn u.q) (deriv u.q) s₀≠0)
    (W : ∀t,wronskian (firstColumn k) (deriv k) (curvatureLoad k) t=0)
    (hs : s∈closure (agreement k u.q)) :
    curvatureLoad k=ᶠ[𝓝 s] fun t=>a*k t^2+b*deriv k t := by
  have hu : ContDiff ℝ ∞ u.q:=u.aq.contDiff
  have df : ContDiff ℝ ∞ (firstColumn k) := hk.pow 2
  have du : ContDiff ℝ ∞ (firstColumn u.q) := hu.pow 2
  have dg:=(contDiff_infty_iff_deriv.mp hk).2
  have dv:=(contDiff_infty_iff_deriv.mp hu).2
  have fc (j) := jets_on_germ_closure hs df du (fun x hx=>by
    have e : k=ᶠ[𝓝 x] u.q:=hx
    exact e.mono fun t ht=>congrArg (fun y : ℝ=>y^2) ht) j
  have gc (j) := jets_on_germ_closure hs dg dv (fun x hx=>by
    have e : k=ᶠ[𝓝 x] u.q:=hx
    exact e.deriv) j
  obtain ⟨i,j,det⟩:=analytic_row_minors (u.aq.pow 2) u.aq.deriv anchor s
  have det' : rowMinor (firstColumn k) (deriv k) i j s≠0 := by
    unfold rowMinor
    rw [fc i,fc j,gc i,gc j]
    exact det
  obtain ⟨C,D,law⟩:=independent_rows_fit df dg (load_smooth hk) W det'
  obtain ⟨y,ey,fit⟩:=((mem_closure_iff_frequently.mp hs).and_eventually law.eventually_nhds).exists
  have ku : k=ᶠ[𝓝 y] u.q:=ey
  have fitU : curvatureLoad u.q=ᶠ[𝓝 y] fun t=>C*(firstColumn u.q) t+D*deriv u.q t := by
    filter_upwards [fit,load_congr ku,ku,ku.deriv] with t et eh ek ed
    dsimp only [firstColumn] at *
    simpa only [←eh,←ek,←ed] using et
  have phys : curvatureLoad u.q=ᶠ[𝓝 y] fun t=>a*(firstColumn u.q) t+b*deriv u.q t :=
    Eventually.of_forall fun t=>load_eq (k:=u.q) (s:=t) (a:=a) (b:=b) (u.scalar t)
  obtain ⟨I,J,rank⟩:=analytic_row_minors (u.aq.pow 2) u.aq.deriv anchor y
  obtain ⟨rfl,rfl⟩:=unique_germ_fit du dv rank fitU phys
  exact law

theorem general_agreement_closed {k : ℝ→ℝ} {a b s₀ : ℝ} (hk : ContDiff ℝ ∞ k)
    (u : StressReference a b) (anchor : minor (firstColumn u.q) (deriv u.q) s₀≠0)
    (W : ∀t,wronskian (firstColumn k) (deriv k) (curvatureLoad k) t=0) :
    IsClosed (agreement k u.q) := by
  apply isClosed_of_closure_subset
  intro s hs
  have hu : ContDiff ℝ ∞ u.q:=u.aq.contDiff
  have eqs (n : ℕ) := jets_on_germ_closure hs hk hu (fun _ hx=>hx) n
  have ex : ∃m, iteratedDeriv m k s≠0 := by
    by_contra! z
    have zz : u.q=fun _=>0 := analytic_flat_global u.aq s (fun n=>(eqs n).symm.trans (z n))
    exact anchor (by rw [zz];simp [minor,firstColumn])
  classical
  let m:=Nat.find ex
  have lead : iteratedDeriv m k s≠0 := Nat.find_spec ex
  have zero (j : ℕ) (hj : j<m) : iteratedDeriv j k s=0 := not_not.mp (Nat.find_min ex hj)
  let R:=u.R
  have hr : ContDiff ℝ ∞ R:=u.ar.contDiff
  have flat (n : ℕ) : iteratedDeriv n (fun x=>numerator k b x-k x*R x) s=0 := by
    have ez (t : ℝ) (ht : t∈agreement k u.q) :
        (fun x=>numerator k b x-k x*R x)=ᶠ[𝓝 t] (fun _=>0) := by
      have ek : k=ᶠ[𝓝 t] u.q:=ht
      filter_upwards [ek,(force_congr ek).deriv] with y hy hF
      change deriv (force k) y+b-k y*R y=0
      rw [hF,hy]
      exact sub_eq_zero.mpr (u.num y)
    have z:=jets_on_germ_closure hs ((numerator_smooth hk b).sub (hk.mul hr)) contDiff_const ez n
    simpa using z
  have rate:=general_boundary_rate_law hk u anchor W hs
  have nz:=finite_order_eventually_ne_zero k s m hk zero lead
  have off : ∀ᶠ y in 𝓝[≠] s,HasDerivAt (fun t=>numerator k b t/k t) (supportDerivative k a y) y := by
    filter_upwards [rate.filter_mono nhdsWithin_le_nhds,nz] with y hy hny
    exact quotient_derivative hk hy hny
  obtain ⟨H,value,num,dH⟩:=quotient_extension m (numerator_smooth hk b) hk hr
    (supportDerivative_smooth hk a).continuous.continuousAt (fun j _=>flat j) zero lead off
  have eqn : stress k H s=stress u.q R s := by
    have k0 : k s=u.q s := eqs 0
    have k1 : deriv k s=deriv u.q s := by simpa only [iteratedDeriv_one] using eqs 1
    have hF:=jets_on_germ_closure hs (force_smooth hk) (force_smooth hu)
      (fun x hx=>force_congr hx) 0
    funext i
    fin_cases i
    · exact k0
    · exact k1
    · exact hF
    · exact value
  have same:=stress_germ_unique (local_stress hk num dH) (local_stress hu (Eventually.of_forall u.num) (Eventually.of_forall u.dR)) eqn
  exact same.mono (fun _ ht=>congrFun ht 0)

#print axioms general_agreement_closed
end ClosedSimilarity.IntrinsicRecognition
