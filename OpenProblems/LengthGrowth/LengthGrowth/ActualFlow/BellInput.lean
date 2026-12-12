import LengthGrowth.ActualFlow.BellInputBase
import LengthGrowth.ActualFlow.BellTwin

/-! The first three actual physical derivatives of the perturbation,
measured on the common reference interval. The bounds are uniform in
time up to the exponential factor, outside a null set for each pair. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 850000

variable {a : Profile} {L b c H P R D η K M N J ρ F T : ℝ}

private theorem pen_powers (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (hc : |c| ≤ 1/2)
    (hP : 1 ≤ P) (hH : 0 ≤ H) (hd : |b-c| ≤ P*H) (i : ℕ) (hi : i ≤ 4) :
    PairSup L H (128*P) (fun _ => (stretch L b)⁻¹ ^ i)
      (fun _ => (stretch L c)⁻¹ ^ i) := by
  have h (z : ℝ) (hz : |z| ≤ 1/2) :
      PointCap L (128*P) (fun _ => (stretch L z)⁻¹ ^ i) := by
    refine ⟨by positivity,continuous_const,fun _ _ => ?_⟩
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (stretch_inv_bound hL hz) _).trans
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi).trans (by linarith))
  refine ⟨h b hb,h c hc,by positivity,continuous_const.sub continuous_const,fun _ _ => ?_⟩
  rw [Pi.sub_apply,mul_assoc]
  exact (stretch_pow_lip hL hb hc i hi).trans
    (mul_le_mul_of_nonneg_left ((div_le_self (abs_nonneg _) hL).trans hd) (by norm_num))

private theorem pen_tail (ha : Matching.Front a) :
    ∃ A : ℝ, 0 < A ∧ ∀ {L b c H P : ℝ}, 2 ≤ L → |b| ≤ 1/2 → |c| ≤ 1/2 →
      1 ≤ P → 0 ≤ H → |b-c| ≤ P*H → ∀ i : ℕ, i ≤ 4 →
      PairSup L H (A*P*Real.exp (-(1/64)*L)) (tailRow a L b i) (tailRow a L c i) := by
  obtain ⟨A,hA,hh⟩ := bell_tail ha
  refine ⟨A,hA,?_⟩
  intro L b c H P hL hb hc hP hH hd i hi
  have aux {z : ℝ} (hz : |z| ≤ 1/2) :
      PointCap L (A*P*Real.exp (-(1/64)*L)) (tailRow a L z i) :=
    ⟨by positivity,tailRow_cont _ _ _ _,fun x hx => (hh hL hz hz i hi x hx).1.trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA.le hP) (Real.exp_pos _).le)⟩
  refine ⟨aux hb,aux hc,by positivity,(aux hb).cont.sub (aux hc).cont,fun x hx => ?_⟩
  exact (hh hL hb hc i hi x hx).2.trans
    ((mul_le_mul_of_nonneg_left hd (by positivity :
      0 ≤ A * Real.exp (-(1/64)*L))).trans_eq (by ring))

namespace ReadFamily

variable (S : ReadFamily a R D η K M N J ρ F T)

private theorem pen_cont (g : Forcing) (t : ℝ) :
    Continuous (S.u g t) ∧ Continuous (S.ux g t) ∧ Continuous (S.init.P.upper g 0 t) :=
  ⟨(S.init.P.path_cont S.init.modes g 0).uncurry_left t,
   (S.init.P.path_cont S.init.modes g 1).uncurry_left t,
   S.init.P.upper_cont S.init.modes g 0 t⟩

theorem pen_ball (ha : Matching.Front a) (hw : 0 < a.w) (hD : 0 < D)
    (hη : 0 < η) (hη' : η ≤ a.w/256) (K M N J ρ F T : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ R : ℝ in atTop, ∀ S : ReadFamily a R D η K M N J ρ F T,
      ∀ g j : Forcing, ‖g‖ ≤ 1/R → ‖j‖ ≤ 1/R → ∀ᵐ t ∂half,
        let L := lengthAt R a.w t
        let H := R*‖g-j‖
        let Y := B/R * Real.exp (-η*t)
        PairSup L H Y (S.pen g t 0) (S.pen j t 0) ∧
        PairSup L H Y (S.pen g t 1) (S.pen j t 1) ∧
        PairSq L H Y (S.pen g t 0) (S.pen j t 0) ∧
        PairSq L H Y (S.pen g t 1) (S.pen j t 1) ∧
        PairSq L H Y (S.pen g t 2) (S.pen j t 2) := by
  obtain ⟨A,hA,htail⟩ := pen_tail ha
  obtain ⟨B,hB,hpair⟩ := bell_ball ha hw hD η K M N J ρ F T
  let P := 1 + |sensitivity D a.w η K M N J|
  have hP : 1 ≤ P := le_add_of_nonneg_right (abs_nonneg _)
  refine ⟨A*P + 2*(128*P)*B,by positivity,?_⟩
  filter_upwards [hpair,pen_envelope hw hη',small_ball ha hw hD η K M N J ρ F T hη]
    with R hp he hs S g j hg hj
  have hR := zero_lt_one.trans_le S.domain.long
  have ball {f : Forcing} (hf : ‖f‖ ≤ 1/R) : readBall a R D η K M N J ρ f :=
    (mul_le_mul_of_nonneg_left hf (Real.sqrt_nonneg _)).trans (hs S).1
  filter_upwards [hp S g j hg hj,half_pos] with t hu ht
  let L := lengthAt R a.w t
  let H := R * ‖g-j‖
  let E := Real.exp (-η*t)
  let Y := B/R * E
  have hE : 0 < E := Real.exp_pos _
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hH : 0 ≤ H := by unfold H; positivity
  have hL : 2 ≤ L := S.domain.ready.long t
  have hl : 1 ≤ L := by linarith
  have hb := (S.law (ball hg)).small t
  have hc := (S.law (ball hj)).small t
  have hd : |S.offset g t-S.offset j t| ≤ P * H := S.pen_offset (ball hg) (ball hj) t
  have hT (i : Fin 5) :
      PairSup L H (A*P/R*E) (tailRow a L (S.offset g t) i.val)
        (tailRow a L (S.offset j t) i.val) ∧
      PairSq L H (A*P/R*E) (tailRow a L (S.offset g t) i.val)
        (tailRow a L (S.offset j t) i.val) := by
    have hu := htail hL hb hc hP hH hd i.val (Nat.le_of_lt_succ i.isLt)
    have hx : A*P*Real.exp (-(1/64)*L)*Real.sqrt L ≤ A*P/R*E := by
      rw [mul_assoc (A*P)]
      exact (mul_le_mul_of_nonneg_left (he t ht.le) (by positivity : 0 ≤ A*P)).trans_eq
        (by unfold E; ring)
    exact ⟨hu.up hH ((le_mul_of_one_le_right hu.left.nn (Real.one_le_sqrt.mpr hl)).trans hx),
      (hu.norm (zero_le_one.trans hl)).up₂ hH hx⟩
  have hI (i : Fin 5) := pen_powers hl hb hc hP hH hd i.val (Nat.le_of_lt_succ i.isLt)
  have eq : B*‖g-j‖ * Real.exp (-η*t) = Y*H := by
    unfold Y H E
    field_simp
  obtain ⟨hu,hv,hq⟩ := hu
  rw [eq] at hq
  obtain ⟨cu,cv,cz⟩ := S.pen_cont g t
  obtain ⟨cu',cv',cz'⟩ := S.pen_cont j t
  have sw : PairSup L H Y (S.u g t) (S.u j t) :=
    ⟨⟨hY,cu,hu.pw⟩,⟨hY,cu',hv.pw⟩,⟨mul_nonneg hY hH,cu.sub cu',hq.pw⟩⟩
  have sv : PairSup L H Y (S.ux g t) (S.ux j t) :=
    ⟨⟨hY,cv,hu.pv⟩,⟨hY,cv',hv.pv⟩,⟨mul_nonneg hY hH,cv.sub cv',hq.pv⟩⟩
  have qw : PairSq L H Y (S.u g t) (S.u j t) :=
    ⟨⟨cu,hu.w⟩,⟨cu',hv.w⟩,⟨cu.sub cu',hq.w⟩⟩
  have qv : PairSq L H Y (S.ux g t) (S.ux j t) :=
    ⟨⟨cv,hu.v⟩,⟨cv',hv.v⟩,⟨cv.sub cv',hq.v⟩⟩
  have qz : PairSq L H Y (S.init.P.upper g 0 t) (S.init.P.upper j 0 t) :=
    ⟨⟨cz,hu.z⟩,⟨cz',hv.z⟩,⟨cz.sub cz',hq.z⟩⟩
  dsimp only
  rw [show (A*P + 2*(128*P)*B)/R * Real.exp (-η*t) = A*P/R*E + 2*(128*P)*Y by
    unfold Y E
    ring]
  exact ⟨(hT 0).1.plus ((hI 0).times sw),(hT 1).1.plus ((hI 1).times sv),
    (hT 0).2.plus₂ ((hI 0).act qw),(hT 1).2.plus₂ ((hI 1).act qv),
    (hT 2).2.plus₂ ((hI 2).act qz)⟩

end ReadFamily
end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.pen_ball
