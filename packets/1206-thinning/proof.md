# Removing compact gap ratios

Let A be any set of natural numbers with positive lower density. For each integer K≥1 one can choose a subset B of A still of positive lower density such that every collision z³+w³=x³+y³ with 0<z<x≤y<w in B has all three ratios

(x−z)/(w−y), (y−z)/(w−x), (x+y)/(z+w)

outside [1+1/K,K]. In fact only the first can exceed K. They are the reciprocals of the three fractions used by Davis and Codex. The reduction includes every dilation. It is simultaneous in the three ratios for each fixed K. The argument gives no positive lower bound uniform in K.

Choose c≥1 with at least N/c elements of A below each sufficiently large N. Set k=4K, T=2c, H=T(k+2). At each sufficiently large scale U=Hⁱ take a largest class of ⌊kp/U⌋ among p in A∩[U,TU). There are at most kT classes and at least U roots in this interval. The union B of these selections has lower density at least 1/(kT²H) by using the last complete scale. Any p<q in B satisfy kq≤(k+1)p or q>(k+1)p.

If w and z are close in this sense, then (x−z)/(w−y)=(w²+wy+y²)/(x²+xz+z²)≤w²/z²<1+1/K. The other ratios are smaller since all three numerators exceed their respective denominators by the same amount. Otherwise w>(k+1)z. If w were close to x then 4w≤5x and 4z<x, giving 64(w³+z³)<126x³, impossible. Hence w>(k+1)x. The first ratio is at least w²/(3x²)>K. The excess over one for each other ratio is less than x/(w−x)<1/K.

Finite calibration checks <!-- const:edges -->566<!-- /const --> collisions through 500 for 1≤K≤40, with <!-- const:survivors -->4<!-- /const --> instances meeting both tested separation conditions. It adds constructed near and far witnesses for seven K up to 10¹², <!-- const:probes -->32<!-- /const --> band choices and endpoint checks through exponent 100. No optimality or asymptotic claim follows from these probes.

## Summable exceptional dilations

For any sequence of pairs 0<zᵢ<wᵢ with ∑1/wᵢ finite we can impose one further restriction on B. No pair tzᵢ,twᵢ with t>0 may be contained in B. Remove all positive multiples of wᵢ for i beyond a cutoff where the tail costs less than 1/(2c). Counting multiples leaves at least N/(2c) roots below every sufficiently large N. Now increase the separation parameter k to exceed every prefix wᵢ. For a scaled pair one has k(twᵢ−tzᵢ)≥twᵢ>tzᵢ and twᵢ≤k tzᵢ, contradicting both alternatives of separation. Increasing K only narrows the endpoint regions.

Checks also cover tail deletion on multiples of c for c in {1,2,5,10}, cutoffs N up to 100001 and the first 500 square moduli beyond (2c)². Prefix checks test all 0<z<w<60 at four multipliers through 10²⁰. These checks are independent of any asymptotic count conjecture.
