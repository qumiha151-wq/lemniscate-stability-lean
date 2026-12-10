import LengthGrowth.ActualFlow.RadialNormalizedSlab

noncomputable section
open Set Filter
open scoped Topology ContDiff
open LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.RadialWiener.Coefficients

/-- The material curve remains positively transverse at every nonnegative time.
The initial small norm is the only quantitative assumption. -/
theorem InitialPolar.global_transverse {D:ForwardImmersion} (flow:D.IsNormalFEF)
    {R m:ℝ} {h:ℝ→ℝ} (H:InitialPolar D R m h) {t:ℝ} (ht:0≤t) : transverseAt D t := by
  let G: Set ℝ:={w|transverseAt D (max w 0)}
  have e:∀T:ℝ,0<T→Ico 0 T⊆G→T∈G := by
    intro T zT prior
    have charts : ∀ᶠ w in 𝓝[<] T,Nonempty (FiniteMaterialChart D m (referenceRadius R) (age R) h w) := by
      filter_upwards [Ioo_mem_nhdsLT zT] with w hw
      let S:=(w+T)/2
      have ws:w<S:=by dsimp [S];linarith [hw.2]
      have st:S<T:=by dsimp [S];linarith [hw.2]
      apply normalized_finite_chart H hw.1 ws
      intro v hv
      have good:=prior (show v∈Ico 0 T from ⟨hv.1,hv.2.trans_lt st⟩)
      simpa only [G,mem_ofPred_eq,max_eq_left hv.1] using good
    obtain ⟨U,_,z,_,⟨C⟩⟩:=first_chart_loss_excluded D flow zT H.multiplicity_pos (referenceRadius R)
      (age R) (reference_derivative H.scale_pos zT).continuousAt (fun _ _=>reference_pos H.scale_pos _)
      (fun _ p=>age_derivative H.scale_pos p) (fun _ p=>reference_derivative H.scale_pos p) h H.small charts
    simpa only [G,mem_ofPred_eq,max_eq_left zT.le] using transverse_of_atlas z zT.le C
  have start:(0:ℝ)∈G:=by simpa only [G,mem_ofPred_eq,max_self] using H.transverse
  have endpt:=no_first_exit (open_transverse_times D) start e (show t∈Ici 0 from ht)
  simpa only [G,mem_ofPred_eq,max_eq_left ht] using endpt

theorem InitialPolar.global_atlas {D:ForwardImmersion} (flow:D.IsNormalFEF)
    {R m:ℝ} {h:ℝ→ℝ} (H:InitialPolar D R m h) :
    Nonempty (OneSidedPolarAtlas D (Ici 0) (Ioi 0) (period*m) id) :=
  material_halfline_atlas D (mul_pos period_pos H.multiplicity_pos) id contDiff_id H.lift
    (fun _=>by simp only [id_eq,H.period_eq]) (fun _ ht=>H.global_transverse flow ht)

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.InitialPolar.global_atlas
