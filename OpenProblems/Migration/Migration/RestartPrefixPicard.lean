import Migration.RestartShrinkingSpectrum
import Migration.RestartFieldProduct

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel
variable {a H : ℝ}

private theorem prefix_add (leH:a≤H) (x y:Spectrum H) :
    prefixSpectrum leH (x+y)=prefixSpectrum leH x+prefixSpectrum leH y := by
  apply Subtype.ext;funext n;apply ContinuousMap.ext;intro t;rfl

private theorem prefix_smul (leH:a≤H) (r:ℝ) (x:Spectrum H) :
    prefixSpectrum leH (r • x)=r • prefixSpectrum leH x := by
  apply Subtype.ext;funext n;apply ContinuousMap.ext;intro t;rfl

private theorem prefix_multiplier (leH:a≤H) (w:ℤ→ℂ) (hw:∀n,‖w n‖≤1) (x:Spectrum H) :
    prefixSpectrum leH (multiplier w hw x)=multiplier w hw (prefixSpectrum leH x) := by
  apply Subtype.ext;funext n;apply ContinuousMap.ext;intro t;rfl

private theorem prefix_product (leH:a≤H) (x y:Spectrum H) :
    prefixSpectrum leH (product x y)=product (prefixSpectrum leH x) (prefixSpectrum leH y) := by
  apply Subtype.ext;funext n
  apply ContinuousMap.ext;intro t
  change product x y n (prefixTime leH t)=product (prefixSpectrum leH x) (prefixSpectrum leH y) n t
  rw [Field.product_at,Field.product_at]
  rfl

theorem prefix_rhs (leH:a≤H) (x:Spectrum H) :
    prefixSpectrum leH (angleRhs x)=angleRhs (prefixSpectrum leH x) := by
  simp only [angleRhs,prefix_add,prefix_smul,prefix_product,prefix_multiplier]

theorem prefix_lift (ha:0<a) (leH:a≤H) (x:Spectrum H) :
    prefixSpectrum leH (lift (ha.trans_le leH) x)=lift ha (prefixSpectrum leH x) := by
  apply Subtype.ext;funext n
  apply ContinuousMap.ext;intro t
  change (1+(n:ℝ)^2:ℝ) • mode (n:ℝ) (IccExtend (ha.trans_le leH).le (x n)) (t:ℝ)=
    (1+(n:ℝ)^2:ℝ) • mode (n:ℝ) (IccExtend ha.le (prefixSpectrum leH x n)) (t:ℝ)
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.2.1] at hs
  have sa:s∈Icc (0:ℝ) a:=⟨hs.1,hs.2.trans t.2.2⟩
  have sh:s∈Icc (0:ℝ) H:=⟨hs.1,sa.2.trans leH⟩
  apply congrArg (fun q:ℂ=>(Real.exp ((s-(t:ℝ))*(n:ℝ)^4):ℂ)*q)
  calc
    IccExtend (ha.trans_le leH).le (x n) s=x n ⟨s,sh⟩ := IccExtend_of_mem _ _ sh
    _ = prefixSpectrum leH x n ⟨s,sa⟩ := rfl
    _ = IccExtend ha.le (prefixSpectrum leH x n) s := (IccExtend_of_mem _ _ sa).symm

theorem prefix_picard (ha:0<a) (leH:a≤H) (d:Data) (x:Spectrum H) :
    prefixSpectrum leH (picard (ha.trans_le leH) d x)=picard ha d (prefixSpectrum leH x) := by
  have ht : prefixSpectrum leH (heat H d)=heat a d := by
    apply Subtype.ext;funext n;apply ContinuousMap.ext;intro t;rfl
  rw [picard,picard,prefix_add,ht,prefix_lift ha,prefix_rhs]

theorem prefix_fixed (ha:0<a) (leH:a≤H) (d:Data) {x:Spectrum H}
    (fixed:picard (ha.trans_le leH) d x=x) :
    picard ha d (prefixSpectrum leH x)=prefixSpectrum leH x := by rw [←prefix_picard,fixed]

theorem initialTrace_of_fixed (hH:0<H) (d:Data) {x:Spectrum H} (fixed:picard hH d x=x) :
    initialTrace hH.le x=d := by
  apply Subtype.ext;funext n
  have e:=congrArg (fun (y:Spectrum H)=>y n ⟨0,le_rfl,hH.le⟩) fixed
  change (Real.exp (-(0:ℝ)*(n:ℝ)^4):ℂ)*d n+
    (1+(n:ℝ)^2:ℝ) • mode (n:ℝ) (IccExtend hH.le (angleRhs x n)) 0=x n ⟨0,le_rfl,hH.le⟩ at e
  change x n ⟨0,le_rfl,hH.le⟩=d n
  simpa [mode] using e.symm

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.prefix_picard
