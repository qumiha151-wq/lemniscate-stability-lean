import Migration.Carrier.Frequency.TranslationPair

/-! # The geometric correction is a translation and leaves both components centered -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency

variable {f g : ℝ → ℂ}

theorem Translation.pair_zero (a : Translation g) (h : Continuous f) (p : Centered f) :
    pairing g f = 0 := by
  obtain ⟨U,V,W,Z,rfl⟩ := a
  let c := fun x => (translate U V x:ℂ)
  let d := fun x => (translate W Z x:ℂ)
  have b : (fun x => conj (pairC (translate U V) (translate W Z) x)*f x) =
      (fun x => c x*f x + (-Complex.I)*(d x*f x)) := by
    funext x
    rw [pair_expr,map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I]
    unfold c d
    ring
  rw [pairing,b,avg_add,avg_const_mul]
  · unfold c d
    rw [single_zero h p,single_zero h p]
    ring
  · exact (Complex.continuous_ofReal.comp (translate_cont U V)).mul h
  · exact continuous_const.mul ((Complex.continuous_ofReal.comp (translate_cont W Z)).mul h)

def correcting (a : ℝ → ℝ) :=
  translate (moment ty a / (4*π/3)) (-moment tx a / (2*π/3))

def correction (f : ℝ → ℂ) :=
  pairC (correcting (fun x => (f x).re)) (correcting (fun x => (f x).im))

def removeC (f : ℝ → ℂ) (x : ℝ) := f x + correction f x

theorem correction_translation (f : ℝ → ℂ) : Translation (correction f) :=
  ⟨_,_,_,_,rfl⟩

theorem correction_cont (f : ℝ → ℂ) : Continuous (correction f) :=
  pair_cont (translate_cont ..) (translate_cont ..)

theorem removeC_centered (c : Continuous f) : Centered (removeC f) :=
  ⟨remove_balanced (Complex.continuous_re.comp c),remove_balanced (Complex.continuous_im.comp c)⟩

theorem removeC_cont (c : Continuous f) : Continuous (removeC f) := c.add (correction_cont f)

theorem removeC_cyclic (q : Cyclic f) : Cyclic (removeC f) := by
  intro x
  simp only [removeC,correction,pairC,correcting,translate_period _ _ x,q x]

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.Translation.pair_zero
#print axioms MigrationGeometry.Carrier.Frequency.removeC_centered
#print axioms MigrationGeometry.Carrier.Frequency.removeC_cyclic
