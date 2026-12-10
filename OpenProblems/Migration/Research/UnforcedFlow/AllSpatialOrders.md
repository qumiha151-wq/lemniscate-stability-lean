# Spatial smoothness throughout one native time interval

For every smooth real periodic initial angle, `AngleRecovery.all_orders_launch` constructs a positive interval on which the real angle solves its classical evolution equation. Every spatial derivative exists and is jointly continuous in the spatial label and native time, also at time zero and at the upper endpoint. The same time interval works for every derivative order.

The Fourier path coefficients take their norms in the supremum norm over the whole native interval. Define their $j$th moment by summing these norms with weights $(1+|n|)^j$. These weights are submultiplicative under frequency addition. Products, the three bounded multipliers in the angular equation, and hence its entire nonlinear forcing preserve each finite moment. Integration by parts gives all moments for the scaled Fourier coefficients of a smooth periodic initial angle.

The fourth-order heat kernel bounds the contribution of the forcing to the $n$th path coefficient after multiplication by $n^4/(1+n^2)$. Since $1+|n|\le3(1+n^4/(1+n^2))$, induction from the existing unweighted trajectory gives every moment of the same solution on the same slab. Differentiating the resulting absolutely convergent series identifies all spatial derivatives. Its time derivative on the interior agrees with the real angular equation used in the plane-curve reconstruction.

This result concerns spatial smoothness on the local interval. Its duration is existential and it supplies no terminal position for the migration calculation.
