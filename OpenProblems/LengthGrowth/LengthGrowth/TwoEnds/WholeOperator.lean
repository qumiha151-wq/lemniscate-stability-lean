import LengthGrowth.TwoEnds.LineCoordinates

/-! # The unrestricted whole-line linearization acting on a genuine Sobolev domain -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

open Quarter Matching

variable {v : ℝ → ℝ}

def unite (x y : Jet) (i : Fin 5) : Whole := splice (x i,(-1:ℂ)^i.val • y i)

theorem unite_ae (x y : Jet) (i : Fin 5) : ⇑(unite x y i) =ᵐ[volume] lineField x y i := by
  unfold unite
  apply both_sides
  · filter_upwards [half_pos,splice_pos (x i,(-1:ℂ)^i.val • y i)] with s p e
    rw [lineField_pos _ _ _ p]
    exact e
  · filter_upwards [half_pos,splice_neg (x i,(-1:ℂ)^i.val • y i),Lp.coeFn_smul ((-1:ℂ)^i.val) (y i)]
      with s p e f
    rw [lineField_neg _ _ _ p]
    exact e.trans f

theorem WholeH4.congr {f g : Fin 5 → ℝ → ℂ} (h : WholeH4 f)
    (e : ∀ i, f i =ᵐ[volume] g i) : WholeH4 g := by
  refine ⟨fun i => (h.1 i).ae_eq (e i),fun i => ?_⟩
  obtain ⟨F,c,a,b⟩ := h.2 i
  refine ⟨F,c,a.trans (e _),fun s t => ?_⟩
  rw [b]
  exact intervalIntegral.integral_congr_ae ((e i.succ).mono fun _ p _ => p)

theorem unite_iff : WholeH4 (fun i => ⇑(unite x y i)) ↔ Transmits x y :=
  ⟨fun h => whole_iff.mp (h.congr (unite_ae x y)),
    fun h => h.whole.congr (fun i => (unite_ae x y i).symm)⟩

def ArmModel.line (M : ArmModel a) : (Jet × Jet) →L[ℂ] Whole :=
  splice.comp (M.op.prodMap M.op)

theorem ArmModel.line_action (M : ArmModel a) (h : Matching.Front a)
    (hv : ContDiff ℝ 4 v) (m : SquareLine v) :
    ⇑(M.line (m.right,m.left)) =ᵐ[volume]
      fun s => Complex.ofReal (anchoredLinear a.k v s) := by
  change ⇑(splice (M.op m.right,M.op m.left)) =ᵐ[volume] _
  apply both_sides
  · exact (splice_pos _).trans (M.action h hv m.pos)
  · filter_upwards [splice_neg (M.op m.right,M.op m.left),
      M.action h (reverseV_smooth hv) m.neg] with s u w
    rw [reverse_linear h hv]
    exact u.trans w

theorem ArmModel.line_variation (M : ArmModel a) (h : Matching.Front a)
    (hv : ContDiff ℝ 4 v) (m : SquareLine v) :
    WholeH4 (fun i => ⇑(unite m.right m.left i)) ∧
    (∀ i, ⇑(unite m.right m.left i) =ᵐ[volume] fun s => Complex.ofReal (iteratedDeriv i.val v s)) ∧
    ∀ᵐ s ∂volume, HasDerivAt (fun t : ℝ => Complex.ofReal
      (anchoredB (fun r => a.k r + t * v r) s)) (M.line (m.right,m.left) s) 0 := by
  refine ⟨unite_iff.mpr (m.transmits hv),fun i => (unite_ae _ _ i).trans (m.read i),?_⟩
  filter_upwards [M.line_action h hv m] with s e
  rw [e]
  exact (anchoredB_variation
    (a.smooth.1.of_le (by exact WithTop.coe_le_coe.mpr (le_top (a := (4 : ENat))))) hv s).ofReal_comp

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.unite_iff
#print axioms LengthGrowth.TwoEnds.ArmModel.line_action
#print axioms LengthGrowth.TwoEnds.ArmModel.line_variation
