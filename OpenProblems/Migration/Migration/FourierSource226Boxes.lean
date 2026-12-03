import Migration.RiccatiRadixGeometry
import Migration.FourierSource226Weights

noncomputable section
set_option autoImplicit false
namespace MigrationGeometry.NormalJacobi.Rounding.Input
open FourierWitness FourierWitness.Radix

/-- Integer coefficients with time and space frequencies bounded in absolute value. -/
def FrequencyGrid (f : Poly) (J K : ℤ) : Prop := Gaussian f ∧ Box f (-J) J (-K) K

theorem FrequencyGrid.enlarge {f : Poly} {J K U V : ℤ} (h : FrequencyGrid f J K)
    (j : J≤U) (k : K≤V) : FrequencyGrid f U V :=
  ⟨h.1,h.2.mono (neg_le_neg j) j (neg_le_neg k) k⟩

theorem FrequencyGrid.add {f g : Poly} {J K U V : ℤ} (hf : FrequencyGrid f J K)
    (hg : FrequencyGrid g U V) : FrequencyGrid (f+g) (max J U) (max K V) := by
  have a:=hf.enlarge (le_max_left J U) (le_max_left K V)
  have b:=hg.enlarge (le_max_right J U) (le_max_right K V)
  exact ⟨a.1.add b.1,a.2.add b.2⟩

theorem FrequencyGrid.sub {f g : Poly} {J K U V : ℤ} (hf : FrequencyGrid f J K)
    (hg : FrequencyGrid g U V) : FrequencyGrid (f-g) (max J U) (max K V) := by
  have a:=hf.enlarge (le_max_left J U) (le_max_left K V)
  have b:=hg.enlarge (le_max_right J U) (le_max_right K V)
  exact ⟨a.1.sub b.1,a.2.sub b.2⟩

theorem FrequencyGrid.mul {f g : Poly} {J K U V : ℤ} (hf : FrequencyGrid f J K)
    (hg : FrequencyGrid g U V) : FrequencyGrid (f*g) (J+U) (K+V) :=
  ⟨hf.1.mul hg.1,by simpa only [neg_add] using hf.2.mul hg.2⟩

theorem FrequencyGrid.constant {r : ℝ} (integer : ∃ a : ℤ,(a:ℝ)=r) :
    FrequencyGrid (C (r:ℂ)) 0 0 := by
  rcases integer with ⟨a,rfl⟩
  exact ⟨gaussian_C ⟨a,0,by simp⟩,by simpa only [neg_zero] using box_C ((a:ℝ):ℂ)⟩

theorem FrequencyGrid.scale {f : Poly} {J K : ℤ} (h : FrequencyGrid f J K) {r : ℝ}
    (integer : ∃a : ℤ,(a:ℝ)=r) : FrequencyGrid (realScale r f) J K := by
  simpa only [zero_add,realScale] using (FrequencyGrid.constant integer).mul h

theorem modes_grid {J K : ℤ} (l : List Mode)
    (terms : ∀z∈l, InBox (z.time,z.space) (-J) J (-K) K) : FrequencyGrid (modesPoly l) J K := by
  induction l with
  | nil => exact ⟨gaussian_zero,box_zero (-J) J (-K) K⟩
  | cons z l ih =>
    have zint : Gaussian z.monomial := by
      apply gaussian_single
      refine ⟨z.re,z.im,?_⟩;apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    have zbox : Box z.monomial (-J) J (-K) K := box_single _ _ (terms z (by simp))
    have tail:=ih (fun w hw=>terms w (List.mem_cons_of_mem _ hw))
    exact ⟨zint.add tail.1,zbox.add tail.2⟩

theorem raw_mode_box (a : Raw) (u : ℤ×ℤ) {J K : ℕ} (j : a.time≤J) (k : a.space≤K) :
    ∀z∈a.signedModes u,InBox (z.time,z.space) (-(J:ℤ)) J (-(K:ℤ)) K := by
  intro z hz
  by_cases ht : a.time=0 <;> by_cases hs : a.space=0
  all_goals simp [Raw.signedModes,ht,hs,Mode.reflected] at hz
  · subst z;simp only [InBox];omega
  · rcases hz with rfl|rfl <;> simp only [InBox] <;> omega
  · rcases hz with rfl|rfl <;> simp only [InBox] <;> omega
  · rcases hz with rfl|rfl|rfl|rfl <;> simp only [InBox] <;> omega

theorem center_grid (s : Spec) (l : List Raw) (J K : ℕ)
    (h : l.all (fun a=>decide (a.time≤J ∧ a.space≤K))=true) :
    FrequencyGrid (centerPoly s l) J K := by
  apply modes_grid
  intro z hz
  obtain ⟨a,ha,hz⟩:=List.mem_flatMap.mp hz
  obtain ⟨hj,hk⟩:=of_decide_eq_true (List.all_eq_true.mp h a ha)
  exact raw_mode_box a _ hj hk z hz

namespace Source226
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem raw_frequency_rectangles :
    angle.all (fun a=>decide (a.time≤10 ∧ a.space≤97))=true ∧
    witnessA.all (fun a=>decide (a.time≤4 ∧ a.space≤108))=true ∧
    witnessB.all (fun a=>decide (a.time≤4 ∧ a.space≤108))=true ∧
    witnessC.all (fun a=>decide (a.time≤4 ∧ a.space≤108))=true := by decide +kernel

theorem v_grid : FrequencyGrid vPoly 10 97 := center_grid vSpec angle 10 97 raw_frequency_rectangles.1
theorem w_grid : FrequencyGrid wPoly 10 97 := center_grid wSpec angle 10 97 raw_frequency_rectangles.1
theorem j_grid : FrequencyGrid jPoly 10 97 := center_grid jSpec angle 10 97 raw_frequency_rectangles.1
theorem c_grid : FrequencyGrid cPoly 4 108 := center_grid cSpec witnessC 4 108 raw_frequency_rectangles.2.2.2
theorem dc_grid : FrequencyGrid dcPoly 4 108 := center_grid dcSpec witnessC 4 108 raw_frequency_rectangles.2.2.2
theorem b_grid : FrequencyGrid bPoly 4 108 := center_grid bSpec witnessB 4 108 raw_frequency_rectangles.2.2.1
theorem db_grid : FrequencyGrid dbPoly 4 108 := center_grid dbSpec witnessB 4 108 raw_frequency_rectangles.2.2.1
theorem a_grid : FrequencyGrid aPoly 4 108 := center_grid aSpec witnessA 4 108 raw_frequency_rectangles.2.1
theorem da_grid : FrequencyGrid daPoly 4 108 := center_grid daSpec witnessA 4 108 raw_frequency_rectangles.2.1

theorem cross_grid : FrequencyGrid (crossPolynomial F dbPoly cPoly bPoly aPoly) 8 216 := by
  exact ((db_grid.add c_grid).scale ⟨F,by norm_cast⟩).sub (b_grid.mul a_grid)

theorem low_grid : FrequencyGrid (lowPolynomial F vPoly daPoly bPoly aPoly) 20 216 := by
  have z:=FrequencyGrid.constant (r:= -(F:ℝ)^2) ⟨-(F:ℤ)^2,by push_cast;rfl⟩
  have v:=(v_grid.mul v_grid).scale (r:=100) ⟨100,by norm_num⟩
  have d:=da_grid.scale (r:=40*(F:ℝ)) ⟨40*(F:ℤ),by push_cast;rfl⟩
  have b:=b_grid.scale (r:=80*(F:ℝ)) ⟨80*(F:ℤ),by push_cast;rfl⟩
  have a:=(a_grid.mul a_grid).scale (r:=40) ⟨40,by norm_num⟩
  exact ((((z.sub v).add d).add b).sub a)

theorem top_grid : FrequencyGrid (topPolynomial F vPoly wPoly jPoly dcPoly bPoly) 40 388 := by
  have z:=FrequencyGrid.constant (r:=39*(F:ℝ)^4) ⟨39*(F:ℤ)^4,by push_cast;rfl⟩
  have w:=(w_grid.mul w_grid).scale (r:=120*(F:ℝ)^2) ⟨120*(F:ℤ)^2,by push_cast;rfl⟩
  have j:=(v_grid.mul j_grid).scale (r:=140*(F:ℝ)^2) ⟨140*(F:ℤ)^2,by push_cast;rfl⟩
  have v:=((v_grid.mul v_grid).mul (v_grid.mul v_grid)).scale (r:=50) ⟨50,by norm_num⟩
  have d:=dc_grid.scale (r:=40*(F:ℝ)^3) ⟨40*(F:ℤ)^3,by push_cast;rfl⟩
  have b:=(b_grid.mul b_grid).scale (r:=40*(F:ℝ)^2) ⟨40*(F:ℤ)^2,by push_cast;rfl⟩
  exact (((((z.add w).add j).add v).add d).sub b)

theorem cross_radix_fits : Fits (crossPolynomial F dbPoly cPoly bPoly aPoly) 433 3680 (-216) 8192 :=
  fits_of_box cross_grid.2 (by decide) (by decide) (by decide) (by decide)

theorem low_radix_fits : Fits (lowPolynomial F vPoly daPoly bPoly aPoly) 433 8876 (-216) 32768 :=
  fits_of_box low_grid.2 (by decide) (by decide) (by decide) (by decide)

theorem top_radix_fits : Fits (topPolynomial F vPoly wPoly jPoly dcPoly bPoly) 777 31512 (-388) 65536 :=
  fits_of_box top_grid.2 (by decide) (by decide) (by decide) (by decide)

end Source226
end MigrationGeometry.NormalJacobi.Rounding.Input

#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source226.cross_radix_fits
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source226.low_radix_fits
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source226.top_radix_fits
