import Migration.RiccatiSpectralBound

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi

/-- Pass the spectral bound from the reference to a second curvature field
using only curvature and its first derivative for the perturbation. -/
theorem riccati_curvature_tube
    (k w j K W z z₁ z₂ z₃ z₄ c c₁ b b₁ a a₁ : ℝ → ℝ) {L m : ℝ} (hL : 0 ≤ L)
    (dk : ∀s,HasDerivAt k (w s) s) (dw : ∀s,HasDerivAt w (j s) s)
    (dz : ∀s,HasDerivAt z (z₁ s) s) (dz₁ : ∀s,HasDerivAt z₁ (z₂ s) s)
    (dz₂ : ∀s,HasDerivAt z₂ (z₃ s) s) (dz₃ : ∀s,HasDerivAt z₃ (z₄ s) s)
    (dc : ∀s,HasDerivAt c (c₁ s) s) (db : ∀s,HasDerivAt b (b₁ s) s)
    (da : ∀s,HasDerivAt a (a₁ s) s) (cj : Continuous j) (cz₄ : Continuous z₄)
    (cc₁ : Continuous c₁) (cb₁ : Continuous b₁) (ca₁ : Continuous a₁)
    (cK : Continuous K) (cW : Continuous W)
    (pk : k L=k 0) (pw : w L=w 0) (pz : z L=z 0) (pz₁ : z₁ L=z₁ 0)
    (pz₂ : z₂ L=z₂ 0) (pz₃ : z₃ L=z₃ 0) (pc : c L=c 0) (pb : b L=b 0) (pa : a L=a 0)
    (h₀ : ∀s∈Set.Icc 0 L,m+|riccati01 (b₁ s) (c s) (b s) (a s)| ≤ riccati00 (k s) (w s) (j s) (c₁ s) (b s))
    (h₁ : ∀s∈Set.Icc 0 L,m+|riccati01 (b₁ s) (c s) (b s) (a s)| ≤ riccati11 (k s) (a₁ s) (b s) (a s))
    (tube₁ : ∀s∈Set.Icc 0 L, (5/2)*((K s)^2-(k s)^2)+|7*(K s*W s-k s*w s)|/2 ≤ m)
    (tube₀ : ∀s∈Set.Icc 0 L, ((W s)^2-(w s)^2)/2-(5/4)*((K s)^4-(k s)^4)+|7*(K s*W s-k s*w s)|/2 ≤ m) :
    (∫ s in (0:ℝ)..L,reducedForm (K s) (W s) (z s) (z₁ s) (z₂ s)) ≤
      ∫ s in (0:ℝ)..L,(z s)^2 := by
  have ck := continuous_iff_continuousAt.mpr fun s=>(dk s).continuousAt
  have cw := continuous_iff_continuousAt.mpr fun s=>(dw s).continuousAt
  have cz := continuous_iff_continuousAt.mpr fun s=>(dz s).continuousAt
  have cz₁ := continuous_iff_continuousAt.mpr fun s=>(dz₁ s).continuousAt
  have cz₂ := continuous_iff_continuousAt.mpr fun s=>(dz₂ s).continuousAt
  have ref := periodic_riccati_bound k w j z z₁ z₂ c c₁ b b₁ a a₁ hL dc db da dz dz₁
    ck cw cj cz₂ cc₁ cb₁ ca₁ pc pb pa pz pz₁ h₀ h₁
  have unc := integrated_square 0 k w j z z₁ z₂ z₃ z₄ L dk dw dz dz₁ dz₂ dz₃ cj cz₄ pk pw pz pz₁ pz₂ pz₃
  have red := integrated_reducedForm k w j z z₁ z₂ z₃ z₄ L dk dw dz dz₁ dz₂ dz₃ cj cz₄ pk pw pz pz₁ pz₂ pz₃
  let original := fun s=>squareForm 0 (k s) (w s) (j s) (z s) (z₁ s) (z₂ s)
  let reduced := fun s=>reducedForm (k s) (w s) (z s) (z₁ s) (z₂ s)
  let trial := fun s=>reducedForm (K s) (W s) (z s) (z₁ s) (z₂ s)
  let margin := fun s=>m*((z s)^2+(z₁ s)^2)
  have co : Continuous original := by dsimp [original,squareForm,potential]; fun_prop
  have cr : Continuous reduced := by dsimp [reduced,reducedForm]; fun_prop
  have ct : Continuous trial := by dsimp [trial,reducedForm]; fun_prop
  have cm : Continuous margin := by dsimp [margin]; fun_prop
  have same : (∫s in (0:ℝ)..L,original s)=∫s in (0:ℝ)..L,reduced s := unc.symm.trans red
  have cmp (s) (hs:s∈Set.Icc 0 L) : trial s ≤ reduced s+margin s := by
    have h:=perturbation_with_margin (k:=K s) (w:=W s) (k₀:=k s) (w₀:=w s)
      (a:=m) (b:=m) (m:=|7*(K s*W s-k s*w s)|) (d:=1) (by norm_num)
      (by linarith [tube₁ s hs]) (by linarith [tube₀ s hs]) (le_refl _) (z s) (z₁ s) (z₂ s)
    dsimp [trial,reduced,margin]
    linarith only [h]
  have result:=intervalIntegral.integral_mono_on (μ:=volume) hL (ct.intervalIntegrable ..)
    ((cr.add cm).intervalIntegrable ..) cmp
  change (∫s in (0:ℝ)..L,trial s) ≤ ∫s in (0:ℝ)..L,reduced s+margin s at result
  change (∫s in (0:ℝ)..L,original s+margin s) ≤ _ at ref
  rw [intervalIntegral.integral_add (co.intervalIntegrable ..) (cm.intervalIntegrable ..),same] at ref
  rw [intervalIntegral.integral_add (cr.intervalIntegrable ..) (cm.intervalIntegrable ..)] at result
  exact result.trans ref

end MigrationGeometry.NormalJacobi
#print axioms MigrationGeometry.NormalJacobi.riccati_curvature_tube
