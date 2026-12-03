import SolitonClassification.StressGermAnchors

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ClosedSimilarity.IntrinsicRecognition
open ScalarReconstruction

def agreement (k q : ℝ→ℝ) := {s | k=ᶠ[𝓝 s] q}

theorem load_smooth {k : ℝ→ℝ} (hk : ContDiff ℝ ∞ k) : ContDiff ℝ ∞ (curvatureLoad k) := by
  have dg:=(contDiff_infty_iff_deriv.mp hk).2
  have hF:=force_smooth hk
  have hF':=(contDiff_infty_iff_deriv.mp hF).2
  have hF'':=(contDiff_infty_iff_deriv.mp hF').2
  exact ((hk.mul hF'').sub (dg.mul hF')).add ((hk.pow 3).mul hF)

/-- The same two rates extend through a boundary of the agreement set. -/
theorem boundary_rate_law {k : ℝ→ℝ} {a b L s : ℝ} (hk : ContDiff ℝ ∞ k)
    (u : PeriodicSupportProfile a b L) (pos : 0<a) (non : ∃x y,u.k x≠u.k y)
    (W : ∀t,wronskian (firstColumn k) (deriv k) (curvatureLoad k) t=0)
    (hs : s∈closure (agreement k u.k)) :
    curvatureLoad k=ᶠ[𝓝 s] fun t=>a*k t^2+b*deriv k t := by
  have hu:=(coordinates_smooth u).1
  have df : ContDiff ℝ ∞ (firstColumn k) := hk.pow 2
  have du : ContDiff ℝ ∞ (firstColumn u.k) := hu.pow 2
  have dg:=(contDiff_infty_iff_deriv.mp hk).2
  have dv:=(contDiff_infty_iff_deriv.mp hu).2
  have fc (j) := jets_on_germ_closure hs df du (fun x hx=>by
    have e : k=ᶠ[𝓝 x] u.k:=hx
    exact e.mono fun t ht=>congrArg (fun y : ℝ=>y^2) ht) j
  have gc (j) := jets_on_germ_closure hs dg dv (fun x hx=>by
    have e : k=ᶠ[𝓝 x] u.k:=hx
    exact e.deriv) j
  obtain ⟨i,_,j,_,det⟩:=physical_row_rank u hu pos non s
  have det' : rowMinor (firstColumn k) (deriv k) i j s≠0 := by
    unfold rowMinor
    rw [fc i,fc j,gc i,gc j]
    exact det
  obtain ⟨C,D,law⟩:=independent_rows_fit df dg (load_smooth hk) W det'
  obtain ⟨y,ey,fit⟩:=((mem_closure_iff_frequently.mp hs).and_eventually law.eventually_nhds).exists
  have ku : k=ᶠ[𝓝 y] u.k:=ey
  have fitU : curvatureLoad u.k=ᶠ[𝓝 y] fun t=>C*(firstColumn u.k) t+D*deriv u.k t := by
    filter_upwards [fit,load_congr ku,ku,ku.deriv] with t et eh ek ed
    dsimp only [firstColumn] at *
    simpa only [←eh,←ek,←ed] using et
  have phys : curvatureLoad u.k=ᶠ[𝓝 y] fun t=>a*(firstColumn u.k) t+b*deriv u.k t :=
    Eventually.of_forall fun t=>load_eq (k:=u.k) (s:=t) (a:=a) (b:=b) (scalarEquation_of_periodicSupportProfile u t)
  obtain ⟨I,_,J,_,rank⟩:=physical_row_rank u hu pos non y
  obtain ⟨rfl,rfl⟩:=unique_germ_fit du dv rank fitU phys
  exact law

#print axioms boundary_rate_law
end ClosedSimilarity.IntrinsicRecognition
