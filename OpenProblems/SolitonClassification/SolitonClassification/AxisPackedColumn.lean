import SolitonClassification.AxisPackedState

namespace ClosedSimilarity.AxisReturn.PackedDigits
open SolitonClassification.Rotating
set_option maxHeartbeats 2000000

theorem column_coefficients {H A S : ℤ} {N : ℕ} {st w : Rows} {sq : Series} {a v : State}
    (stateOK : stateCheck H A S N st sq) (columnOK : columnCheck H A S N st sq w)
    (base : st.Holds S (taylorCoeff a) 0) (start : w.Holds S (variationCoeff a v) 0) :
    ∀ n ≤ N, w.Holds S (variationCoeff a v) n := by
  obtain ⟨states,squares⟩ := state_coefficients stateOK base
  simp only [stateCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at stateOK
  obtain ⟨hA,hS,hH,sB,qB,_⟩ := stateOK
  simp only [columnCheck, Bool.and_eq_true, and_assoc] at columnOK
  obtain ⟨wB,eK,eV,eP,eQ,eB,eAngle⟩ := columnOK
  have walk (n : ℕ) (hn : n≤N) : ∀j≤n,w.Holds S (variationCoeff a v) j := by
    induction n with
    | zero => exact fun j hj => by simpa only [Nat.le_zero.mp hj] using start
    | succ n ih =>
      have past := ih (by omega)
      have hn' : n<N := by omega
      have prod (i k : Fin 6) := Series.mul_holds hA (Rows.coord_bound sB i)
        (Rows.coord_bound wB k) le_rfl hH hn'
        (fun j hj => states j (by omega) i) (fun j hj => past j hj k)
      have cube := Series.mul_holds hA qB (Rows.coord_bound wB 0) (by omega) hH hn'
        (fun j hj => squares j (by omega)) (fun j hj => past j hj 0)
      have recur (i : Fin 6) := congrFun (variationCoeff_recurrence a v n) i
      simp only [Pi.smul_apply, smul_eq_mul] at recur
      have next : w.Holds S (variationCoeff a v) (n+1) := by
        intro i
        fin_cases i
        · apply Series.enclosed_derivative (by norm_num) eK hn' (Series.scale_holds 8 (past n le_rfl 1))
          have h := recur 0
          simp [variationRHS] at h
          norm_num
          linear_combination (S:ℝ)*h
        · apply Series.enclosed_derivative (by positivity) eV hn' (Series.add_holds
            (Series.scale_holds (-3) cube) (Series.add_holds (Series.scale_holds (-2*S) (past n le_rfl 2))
            (Series.scale_holds (-2) (Series.add_holds (prod 4 3) (prod 3 4)))))
          have h := recur 1
          simp [variationRHS] at h
          simp only [realConvolution_scaled]
          push_cast
          linear_combination (16*(S:ℝ)^2)*h
        · apply Series.enclosed_derivative hS eP hn' (Series.scale_holds (-1)
            (Series.add_holds (prod 0 3) (prod 3 0)))
          have h := recur 2
          simp [variationRHS] at h
          simp only [realConvolution_scaled]
          push_cast
          linear_combination (S:ℝ)^2*h
        · change (w.coord 3).Holds (n+1) (S*variationCoeff a v (n+1) 3)
          apply Series.enclosed_derivative hS eQ hn' (Series.add_holds (prod 0 2) (prod 2 0))
          have h := recur 3
          simp [variationRHS] at h
          simp only [realConvolution_scaled]
          linear_combination (S:ℝ)^2*h
        · change (w.coord 4).Holds (n+1) (S*variationCoeff a v (n+1) 4)
          apply Series.enclosed_derivative (by norm_num) eB hn' (zero_holds N n)
          have h := recur 4
          change (n+1:ℝ)*variationCoeff a v (n+1) 4 = 0 at h
          simp only [Int.cast_one, one_mul]
          linear_combination (S:ℝ)*h
        · change (w.coord 5).Holds (n+1) (S*variationCoeff a v (n+1) 5)
          apply Series.enclosed_derivative (by norm_num) eAngle hn' (past n le_rfl 0)
          have h := recur 5
          simp [variationRHS] at h
          norm_num
          linear_combination (S:ℝ)*h
      intro j hj
      rcases lt_or_eq_of_le hj with h|rfl
      · exact past j (by omega)
      · exact next
  exact walk N le_rfl

#print axioms column_coefficients
end ClosedSimilarity.AxisReturn.PackedDigits
