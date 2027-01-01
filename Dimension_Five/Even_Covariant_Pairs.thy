theory Even_Covariant_Pairs
  imports Even_Planes
begin

section \<open>No covariant pair of even vectors for $t\neq0$\<close>

context
  fixes \<omega> :: "5 \<Rightarrow> complex"
  assumes \<omega>: "clock \<omega>"
begin

lemmas c5 = clock_facts[OF p5 \<omega>]

lemma fourier_even:
  assumes v: "v $ 4 = v $ 1" "v $ 3 = v $ 2"
  shows "fourier \<omega> v $ 1 = (v $ 0 + (\<omega> 1 + \<omega> 4) * v $ 1 + (\<omega> 2 + \<omega> 3) * v $ 2) / of_real (sqrt 5)"
    "fourier \<omega> v $ 2 = (v $ 0 + (\<omega> 2 + \<omega> 3) * v $ 1 + (\<omega> 1 + \<omega> 4) * v $ 2) / of_real (sqrt 5)"
    "fourier \<omega> v $ 4 = fourier \<omega> v $ 1" "fourier \<omega> v $ 3 = fourier \<omega> v $ 2"
proof -
  have n: "(4 :: 5) * 2 = 3" "(4 :: 5) * 3 = 2" "(4 :: 5) * 4 = 1" "(2 :: 5) * 2 = 4" "(2 :: 5) * 3 = 1" "(2 :: 5) * 4 = 3"
      "(3 :: 5) * 2 = 1" "(3 :: 5) * 3 = 4" "(3 :: 5) * 4 = 2" by simp_all
  have f: "fourier \<omega> v $ i = (\<Sum>u\<in>UNIV. \<omega> (i * u) * v $ u) / of_real (sqrt 5)" for i by (simp add: fourier_def[OF p5 \<omega>])
  note s = f sum_five v mult_zero_right mult_1 mult_1_right n c5(3)
  show "fourier \<omega> v $ 1 = (v $ 0 + (\<omega> 1 + \<omega> 4) * v $ 1 + (\<omega> 2 + \<omega> 3) * v $ 2) / of_real (sqrt 5)"
    "fourier \<omega> v $ 2 = (v $ 0 + (\<omega> 2 + \<omega> 3) * v $ 1 + (\<omega> 1 + \<omega> 4) * v $ 2) / of_real (sqrt 5)"
    "fourier \<omega> v $ 4 = fourier \<omega> v $ 1" "fourier \<omega> v $ 3 = fourier \<omega> v $ 2"
    unfolding s by (rule arg_cong[of _ _ "\<lambda>z. z / _"], algebra)+
qed

lemma chirp_even:
  assumes v: "v $ 4 = v $ 1" "v $ 3 = v $ 2"
  shows "chirp \<omega> s v $ 0 = v $ 0" "chirp \<omega> s v $ 1 = \<omega> s * v $ 1" "chirp \<omega> s v $ 2 = \<omega> (4 * s) * v $ 2"
    "chirp \<omega> s v $ 4 = chirp \<omega> s v $ 1" "chirp \<omega> s v $ 3 = chirp \<omega> s v $ 2"
proof -
  have n: "(4 :: 5) * 4 = 1" "(3 :: 5) * 3 = 4" "(2 :: 5) * 2 = 4" by simp_all
  show "chirp \<omega> s v $ 0 = v $ 0" "chirp \<omega> s v $ 1 = \<omega> s * v $ 1" "chirp \<omega> s v $ 2 = \<omega> (4 * s) * v $ 2"
    "chirp \<omega> s v $ 4 = chirp \<omega> s v $ 1" "chirp \<omega> s v $ 3 = chirp \<omega> s v $ 2"
    unfolding chirp_def[OF p5 \<omega>] vec_lambda_beta n v by (simp_all add: c5(3) mult.commute)
qed

text \<open>The cross product of $(x_0,x_1,x_2)$ and $(y_0,y_1,y_2)$ after a quadratic phase and a Fourier transform.\<close>

lemma cross_sums:
  assumes C: "covariant_pair \<omega> \<tau> x y" and X: "x $ 4 = x $ 1" "x $ 3 = x $ 2" and Y: "y $ 4 = y $ 1" "y $ 3 = y $ 2"
    and l: "1 - 6 * \<tau> \<noteq> 0" and \<tau>: "\<tau> \<noteq> 0"
  shows "(x $ 1 * y $ 2 - x $ 2 * y $ 1) + \<omega> (4 * s) * (x $ 2 * y $ 0 - x $ 0 * y $ 2) + \<omega> s * (x $ 0 * y $ 1 - x $ 1 * y $ 0) \<noteq> 0"
proof
  assume z: "(x $ 1 * y $ 2 - x $ 2 * y $ 1) + \<omega> (4 * s) * (x $ 2 * y $ 0 - x $ 0 * y $ 2) + \<omega> s * (x $ 0 * y $ 1 - x $ 1 * y $ 0) = 0"
  note C' = covariant_fourier[OF p5 \<omega> covariant_chirp[OF p5 \<omega> C, of s]]
  note fx = fourier_even[OF chirp_even(4,5)[OF X, of s]] and fy = fourier_even[OF chirp_even(4,5)[OF Y, of s]]
  have ab: "\<omega> s * \<omega> (4 * s) = 1"
  proof -
    have "s + 4 * s = (1 + 4) * s" by (simp only: distrib_right mult_1)
    also have "(1 + 4 :: 5) = 0" by simp
    finally have "s + 4 * s = 0" by simp
    thus ?thesis unfolding c5(1)[symmetric] by (simp add: c5(3))
  qed
  have g: "(\<omega> 1 + \<omega> 4) + (\<omega> 2 + \<omega> 3) = - 1" by (rule golden_sums(1)[OF \<omega>])
  have "fourier \<omega> (chirp \<omega> s x) $ 1 * fourier \<omega> (chirp \<omega> s y) $ 2 = fourier \<omega> (chirp \<omega> s x) $ 2 * fourier \<omega> (chirp \<omega> s y) $ 1"
    unfolding fx(1,2) fy(1,2) chirp_even[OF X] chirp_even[OF Y] times_divide_times_eq
    by (rule arg_cong[of _ _ "\<lambda>z. z / _"]) (use z ab g in algebra)
  from proportional_even_pair[OF \<omega> C' fx(3,4) fy(3,4) l this] show False using \<tau> by simp
qed

lemma covariant_scale:
  assumes C: "covariant_pair \<omega> \<tau> x y" and a: "a * cnj a = 1" and b: "b * cnj b = 1"
  shows "covariant_pair \<omega> \<tau> (a *s x) (b *s y)"
proof -
  have e: "cinner (a *s u) (a *s v) = cinner u v" if "a * cnj a = 1" for a and u v :: "complex ^ 5"
  proof -
    have "cinner (a *s u) (a *s v) = (a * cnj a) * cinner u v" unfolding cinner_scale_left cinner_scale_right by (simp add: mult_ac)
    thus ?thesis using that by simp
  qed
  show ?thesis using C unfolding covariant_pair_def weyl_scale[OF p5 \<omega>] e[OF a] e[OF b] .
qed

text \<open>A phase that makes $q$ and $r$ conjugate to each other.\<close>

lemma conjugating_phase:
  fixes q r :: complex
  assumes "q * cnj q = r * cnj r" and q: "q \<noteq> 0"
  shows "\<exists>\<theta>. \<theta> * cnj \<theta> = 1 \<and> \<theta> * r = cnj (\<theta> * q)"
proof -
  have m: "cmod q = cmod r"
  proof -
    have "complex_of_real ((cmod q)\<^sup>2) = of_real ((cmod r)\<^sup>2)" using assms(1) unfolding cmod2 .
    hence "(cmod q)\<^sup>2 = (cmod r)\<^sup>2" by (simp only: of_real_eq_iff)
    thus ?thesis by (simp add: power2_eq_iff_nonneg)
  qed
  have r: "r \<noteq> 0" using m q by auto
  have "cmod (cnj q / r) = 1" using m q r by (simp add: norm_divide)
  then obtain c s :: real where cs: "c * c + s * s = 1" "cnj q / r = Complex c s * Complex c s"
  proof -
    assume a: "\<And>c s :: real. c * c + s * s = 1 \<Longrightarrow> cnj q / r = Complex c s * Complex c s \<Longrightarrow> thesis" and "cmod (cnj q / r) = 1"
    then obtain d where d: "cnj q / r = cis d" using complex_norm_eq_1_exp[of "cnj q / r"] by (metis cis_conv_exp mult.commute)
    have "cos (d / 2) * cos (d / 2) + sin (d / 2) * sin (d / 2) = 1" using sin_cos_squared_add[of "d / 2"] by (simp add: power2_eq_square add.commute)
    moreover have "cnj q / r = Complex (cos (d / 2)) (sin (d / 2)) * Complex (cos (d / 2)) (sin (d / 2))"
      unfolding d cis.ctr[symmetric] cis_mult by simp
    ultimately show thesis by (rule a)
  qed
  have 1: "Complex c s * cnj (Complex c s) = 1" using cs(1) by (simp add: complex_eq_iff)
  have "cnj q = Complex c s * Complex c s * r" using cs(2) r by (simp add: field_simps)
  hence "Complex c s * r = cnj (Complex c s) * cnj q" using 1 by algebra
  thus ?thesis using 1 by (intro exI[of _ "Complex c s"]) simp
qed

lemma line_values:
  assumes v: "v $ 4 = v $ 1" "v $ 3 = v $ 2" and z: "z = \<omega> b"
  shows "z ^ 3 * cinner v (weyl \<omega> (1, b) v) = v $ 2 * cnj (v $ 2) + z ^ 3 * (cnj (v $ 1) * v $ 0) + z ^ 2 * (cnj (v $ 0) * v $ 1) + z ^ 4 * (cnj (v $ 2) * v $ 1) + z * (cnj (v $ 1) * v $ 2)"
    "z ^ 2 * cinner v (weyl \<omega> (2, 2 * b) v) = v $ 1 * cnj (v $ 1) + z ^ 2 * (cnj (v $ 2) * v $ 0) + z ^ 3 * (cnj (v $ 0) * v $ 2) + z ^ 4 * (cnj (v $ 2) * v $ 1) + z * (cnj (v $ 1) * v $ 2)"
proof -
  note w = powers[OF \<omega> z]
  have n: "(0 :: 5) + 1 = 1" "(1 :: 5) + 1 = 2" "(2 :: 5) + 1 = 3" "(3 :: 5) + 1 = 4" "(4 :: 5) + 1 = 0"
    "(0 :: 5) + 2 = 2" "(1 :: 5) + 2 = 3" "(2 :: 5) + 2 = 4" "(3 :: 5) + 2 = 0" "(4 :: 5) + 2 = 1" by simp_all
  have d: "\<omega> (2 * b * u) = \<omega> (b * u) * \<omega> (b * u)" for u unfolding c5(1)[symmetric] by (rule arg_cong[of _ _ \<omega>]) (simp add: algebra_simps)
  show "z ^ 3 * cinner v (weyl \<omega> (1, b) v) = v $ 2 * cnj (v $ 2) + z ^ 3 * (cnj (v $ 1) * v $ 0) + z ^ 2 * (cnj (v $ 0) * v $ 1) + z ^ 4 * (cnj (v $ 2) * v $ 1) + z * (cnj (v $ 1) * v $ 2)"
    unfolding weyl_inner[OF p5 \<omega>] sum_five n v w(1-5) using w(6) by algebra
  show "z ^ 2 * cinner v (weyl \<omega> (2, 2 * b) v) = v $ 1 * cnj (v $ 1) + z ^ 2 * (cnj (v $ 2) * v $ 0) + z ^ 3 * (cnj (v $ 0) * v $ 2) + z ^ 4 * (cnj (v $ 2) * v $ 1) + z * (cnj (v $ 1) * v $ 2)"
    unfolding weyl_inner[OF p5 \<omega>] d sum_five n v w(1-5) using w(6) by algebra
qed

text \<open>Let $(1,w,\bar w)$ be the normalised cross product, $\sigma=|q|^2-|r|^2$ and $\varrho=|q'|^2-|r'|^2$.  The overlaps
along the lines of slope $b$ give a trigonometric polynomial in $b$ that vanishes identically.\<close>

lemma slope_relation:
  assumes C: "covariant_pair \<omega> \<tau> x y" and X: "x $ 4 = x $ 1" "x $ 3 = x $ 2" and Y: "y $ 4 = y $ 1" "y $ 3 = y $ 2"
    and w: "x $ 0 = - (w * x $ 1 + cnj w * x $ 2)" "y $ 0 = - (w * y $ 1 + cnj w * y $ 2)"
    and h: "1 + z ^ 3 * w + z ^ 2 * cnj w \<noteq> 0" and z: "z = \<omega> b"
  defines "P \<equiv> \<lambda>v :: complex ^ 5. (v $ 1 * cnj (v $ 1) + v $ 2 * cnj (v $ 2)) + z * (2 * (cnj (v $ 1) * v $ 2)) + z ^ 2 * (cnj (v $ 0) * v $ 1 + cnj (v $ 2) * v $ 0)
      + z ^ 3 * (cnj (v $ 1) * v $ 0 + cnj (v $ 0) * v $ 2) + z ^ 4 * (2 * (cnj (v $ 2) * v $ 1))"
  shows "(y $ 1 * cnj (y $ 1) - y $ 2 * cnj (y $ 2)) * P x + (x $ 1 * cnj (x $ 1) - x $ 2 * cnj (x $ 2)) * P y = 0"
proof -
  define U where "U v = z ^ 3 * cinner v (weyl \<omega> (1, b) v)" for v
  define V where "V v = z ^ 2 * cinner v (weyl \<omega> (2, 2 * b) v)" for v
  let ?h = "1 + z ^ 3 * w + z ^ 2 * cnj w"
  let ?\<sigma> = "x $ 1 * cnj (x $ 1) - x $ 2 * cnj (x $ 2)" and ?\<rho> = "y $ 1 * cnj (y $ 1) - y $ 2 * cnj (y $ 2)"
  note zz = powers(6,7)[OF \<omega> z]
  note Ux = line_values(1)[OF X z, folded U_def] and Uy = line_values(1)[OF Y z, folded U_def]
  note Vx = line_values(2)[OF X z, folded V_def] and Vy = line_values(2)[OF Y z, folded V_def]
  have c: "cnj (U y) = U y" "cnj (V y) = V y"
    unfolding Uy Vy complex_cnj_add complex_cnj_mult complex_cnj_power complex_cnj_cnj zz(2) using zz(1) by algebra+
  have u: "z ^ n * a * cnj (z ^ n * a') = a * cnj a'" for n a a'
  proof -
    have "z * cnj z = 1" unfolding zz(2) using zz(1) by algebra
    hence "z ^ n * cnj (z ^ n) = 1" by (simp flip: power_mult_distrib)
    thus ?thesis by (metis (no_types, opaque_lifting) complex_cnj_mult mult.assoc mult.left_commute mult_1)
  qed
  have "(1, b) \<noteq> (0 :: 5 \<times> 5)" "(2, 2 * b) \<noteq> (0 :: 5 \<times> 5)" by (simp_all add: zero_prod_def)
  hence "cinner x (weyl \<omega> (1, b) x) * cnj (cinner y (weyl \<omega> (1, b) y)) = of_real \<tau>"
    "cinner x (weyl \<omega> (2, 2 * b) x) * cnj (cinner y (weyl \<omega> (2, 2 * b) y)) = of_real \<tau>"
    using C unfolding covariant_pair_def by blast+
  hence "U x * cnj (U y) = of_real \<tau>" "V x * cnj (V y) = of_real \<tau>" unfolding U_def V_def u .
  hence e: "U x * U y = V x * V y" unfolding c by simp
  have dx: "V x = U x + ?\<sigma> * ?h" unfolding Ux Vx w complex_cnj_add complex_cnj_mult complex_cnj_minus complex_cnj_cnj by algebra
  have dy: "V y = U y + ?\<rho> * ?h" unfolding Uy Vy w complex_cnj_add complex_cnj_mult complex_cnj_minus complex_cnj_cnj by algebra
  have "?h * (?\<rho> * (U x + V x) + ?\<sigma> * (U y + V y)) = 0" using e unfolding dx dy by algebra
  hence "?\<rho> * (U x + V x) + ?\<sigma> * (U y + V y) = 0" using h by simp
  moreover have "U x + V x = P x" "U y + V y = P y" unfolding Ux Vx Uy Vy P_def by algebra+
  ultimately show ?thesis by simp
qed

lemma vertical_relation:
  assumes C: "covariant_pair \<omega> \<tau> x y" and X: "x $ 4 = x $ 1" "x $ 3 = x $ 2" and Y: "y $ 4 = y $ 1" "y $ 3 = y $ 2"
  defines "M \<equiv> \<lambda>v :: complex ^ 5. 2 * (v $ 0 * cnj (v $ 0)) - (v $ 1 * cnj (v $ 1) + v $ 2 * cnj (v $ 2))"
  shows "(y $ 1 * cnj (y $ 1) - y $ 2 * cnj (y $ 2)) * M x + (x $ 1 * cnj (x $ 1) - x $ 2 * cnj (x $ 2)) * M y = 0"
proof -
  let ?g = "\<omega> 1 + \<omega> 4" and ?h = "\<omega> 2 + \<omega> 3"
  note g = golden_sums[OF \<omega>]
  have n: "(2 :: 5) * 2 = 4" "(2 :: 5) * 3 = 1" "(2 :: 5) * 4 = 3" and m: "- (1 :: 5) = 4" "- (2 :: 5) = 3" "- (3 :: 5) = 2" "- (4 :: 5) = 1" by simp_all
  have A: "cinner v (weyl \<omega> (0, 1) v) = v $ 0 * cnj (v $ 0) + ?g * (v $ 1 * cnj (v $ 1)) + ?h * (v $ 2 * cnj (v $ 2))"
    and B: "cinner v (weyl \<omega> (0, 2) v) = v $ 0 * cnj (v $ 0) + ?h * (v $ 1 * cnj (v $ 1)) + ?g * (v $ 2 * cnj (v $ 2))"
    if "v $ 4 = v $ 1" "v $ 3 = v $ 2" for v
    unfolding weyl_inner[OF p5 \<omega>] sum_five add_0_right that mult_zero_right mult_1_right mult_1 c5(3) n by algebra+
  have "(0, 1) \<noteq> (0 :: 5 \<times> 5)" "(0, 2) \<noteq> (0 :: 5 \<times> 5)" by (simp_all add: zero_prod_def)
  hence "cinner x (weyl \<omega> (0, 1) x) * cnj (cinner y (weyl \<omega> (0, 1) y)) = of_real \<tau>"
    "cinner x (weyl \<omega> (0, 2) x) * cnj (cinner y (weyl \<omega> (0, 2) y)) = of_real \<tau>"
    using C unfolding covariant_pair_def by blast+
  hence e: "cinner x (weyl \<omega> (0, 1) x) * cnj (cinner y (weyl \<omega> (0, 1) y)) = cinner x (weyl \<omega> (0, 2) x) * cnj (cinner y (weyl \<omega> (0, 2) y))" by simp
  have "(?g - ?h) * ((y $ 1 * cnj (y $ 1) - y $ 2 * cnj (y $ 2)) * M x + (x $ 1 * cnj (x $ 1) - x $ 2 * cnj (x $ 2)) * M y) = 0"
    using e g(1) unfolding A[OF X] A[OF Y] B[OF X] B[OF Y] M_def complex_cnj_add complex_cnj_mult complex_cnj_cnj cnj_clock[OF p5 \<omega>] m by algebra
  thus ?thesis using g(2) by simp
qed

theorem no_even_pair:
  assumes C: "covariant_pair \<omega> \<tau> x y" and X: "x $ 4 = x $ 1" "x $ 3 = x $ 2" and Y: "y $ 4 = y $ 1" "y $ 3 = y $ 2"
    and l: "1 - 6 * \<tau> \<noteq> 0"
  shows "\<tau> = 0"
proof (rule ccontr)
  assume \<tau>: "\<tau> \<noteq> 0"
  define p q r p' q' r' where v: "p = x $ 0" "q = x $ 1" "r = x $ 2" "p' = y $ 0" "q' = y $ 1" "r' = y $ 2"
  note E = even_pair_of_covariant[OF \<omega> C X Y, folded v]
  have l': "(1 - 6 * \<tau>) / 5 \<noteq> 0" using l by simp
  have notkl: "(1 + 4 * \<tau>) / 5 \<noteq> (1 - 6 * \<tau>) / 5" using \<tau> by simp
  define c0 c1 c2 where "c0 = q * r' - r * q'" and "c1 = r * p' - p * r'" and "c2 = p * q' - q * p'"
  have c0: "c0 \<noteq> 0" using proportional_even_pair[OF \<omega> C X Y l, folded v] \<tau> unfolding c0_def by auto
  define w where "w = c1 / c0"
  have W1: "c1 = c0 * w" using c0 by (simp add: w_def)
  have W2: "c2 = c0 * cnj w"
  proof -
    have "c1 * cnj c0 = c0 * cnj c2" using even_pairD(9)[OF E] unfolding c0_def c1_def c2_def .
    hence "cnj (c1 * cnj c0) = cnj (c0 * cnj c2)" by (rule arg_cong)
    hence "cnj c0 * c2 = cnj c1 * c0" by simp
    thus ?thesis using c0 by (simp add: w_def field_simps)
  qed
  have pl: "c0 * (p + w * q + cnj w * r) = 0" "c0 * (p' + w * q' + cnj w * r') = 0"
  proof -
    have "p * c0 + q * c1 + r * c2 = 0" "p' * c0 + q' * c1 + r' * c2 = 0" unfolding c0_def c1_def c2_def by algebra+
    thus "c0 * (p + w * q + cnj w * r) = 0" "c0 * (p' + w * q' + cnj w * r') = 0" unfolding W1 W2 by algebra+
  qed
  have Pl: "p = - (w * q + cnj w * r)" "p' = - (w * q' + cnj w * r')"
  proof -
    have "p + w * q + cnj w * r = 0" "p' + w * q' + cnj w * r' = 0" using pl c0 by simp_all
    thus "p = - (w * q + cnj w * r)" "p' = - (w * q' + cnj w * r')" by algebra+
  qed
  have H: "1 + \<omega> b ^ 3 * w + \<omega> b ^ 2 * cnj w \<noteq> 0" for b
  proof -
    have n: "4 * (b * 2) = b * 3"
    proof -
      have "4 * (b * 2) = b * (4 * 2)" by (simp only: mult_ac)
      also have "(4 :: 5) * 2 = 3" by simp
      finally show ?thesis .
    qed
    have "c0 + \<omega> b ^ 3 * c1 + \<omega> b ^ 2 * c2 \<noteq> 0"
      using cross_sums[OF C X Y l \<tau>, of "b * 2", folded v] unfolding n powers(3,4)[OF \<omega> refl] c0_def c1_def c2_def .
    hence "c0 * (1 + \<omega> b ^ 3 * w + \<omega> b ^ 2 * cnj w) \<noteq> 0" unfolding W1 W2 by (simp add: algebra_simps)
    thus ?thesis by simp
  qed
  define \<sigma> \<rho> where "\<sigma> = q * cnj q - r * cnj r" and "\<rho> = q' * cnj q' - r' * cnj r'"
  define N N' where "N = q * cnj q + r * cnj r" and "N' = q' * cnj q' + r' * cnj r'"
  define g where "g u = (if u = 0 then \<rho> * N + \<sigma> * N' else if u = 1 then \<rho> * (2 * (cnj q * r)) + \<sigma> * (2 * (cnj q' * r'))
      else if u = 2 then \<rho> * (cnj p * q + cnj r * p) + \<sigma> * (cnj p' * q' + cnj r' * p')
      else if u = 3 then \<rho> * (cnj q * p + cnj p * r) + \<sigma> * (cnj q' * p' + cnj p' * r')
      else \<rho> * (2 * (cnj r * q)) + \<sigma> * (2 * (cnj r' * q')))" for u :: 5
  have g: "g 0 = \<rho> * N + \<sigma> * N'" "g 1 = \<rho> * (2 * (cnj q * r)) + \<sigma> * (2 * (cnj q' * r'))" "g 2 = \<rho> * (cnj p * q + cnj r * p) + \<sigma> * (cnj p' * q' + cnj r' * p')"
    "g 3 = \<rho> * (cnj q * p + cnj p * r) + \<sigma> * (cnj q' * p' + cnj p' * r')" "g 4 = \<rho> * (2 * (cnj r * q)) + \<sigma> * (2 * (cnj r' * q'))"
    unfolding g_def by simp_all
  have g0: "g u = 0" for u
  proof (rule fourier_inversion[OF \<omega>])
    fix b
    have "\<rho> * (N + \<omega> b * (2 * (cnj q * r)) + \<omega> b ^ 2 * (cnj p * q + cnj r * p) + \<omega> b ^ 3 * (cnj q * p + cnj p * r) + \<omega> b ^ 4 * (2 * (cnj r * q)))
        + \<sigma> * (N' + \<omega> b * (2 * (cnj q' * r')) + \<omega> b ^ 2 * (cnj p' * q' + cnj r' * p') + \<omega> b ^ 3 * (cnj q' * p' + cnj p' * r') + \<omega> b ^ 4 * (2 * (cnj r' * q'))) = 0"
      using slope_relation[OF C X Y Pl[unfolded v] H refl, folded v] unfolding \<sigma>_def \<rho>_def N_def N'_def .
    thus "(\<Sum>u\<in>UNIV. \<omega> (b * u) * g u) = 0" unfolding sum_five g powers(1-5)[OF \<omega> refl] by algebra
  qed
  have nx: "p * cnj p + 2 * N = 1" and ny: "p' * cnj p' + 2 * N' = 1"
  proof -
    have "cinner x x = 1" "cinner y y = 1" using C unfolding covariant_pair_def by blast+
    thus "p * cnj p + 2 * N = 1" "p' * cnj p' + 2 * N' = 1" unfolding cinner_def sum_five X Y v[symmetric] N_def N'_def by algebra+
  qed
  have "\<rho> * (2 * (p * cnj p) - N) + \<sigma> * (2 * (p' * cnj p') - N') = 0"
    using vertical_relation[OF C X Y, folded v] unfolding \<sigma>_def \<rho>_def N_def N'_def .
  hence rs: "\<rho> = - \<sigma>" using nx ny g0[of 0] unfolding g by algebra
  have z0: "q = 0 \<and> r = 0" if "q * cnj q + r * cnj r = 0" for q r
  proof -
    have "complex_of_real ((cmod q)\<^sup>2 + (cmod r)\<^sup>2) = 0" using that unfolding of_real_add cmod2 .
    hence "(cmod q)\<^sup>2 + (cmod r)\<^sup>2 = 0" by (simp only: of_real_eq_0_iff)
    thus ?thesis by (simp add: add_nonneg_eq_0_iff)
  qed
  have N0: "N \<noteq> 0" "N' \<noteq> 0"
  proof -
    show "N \<noteq> 0"
    proof
      assume N: "N = 0"
      hence "q = 0 \<and> r = 0" unfolding N_def by (rule z0)
      thus False using nx Pl(1) N by simp
    qed
    show "N' \<noteq> 0"
    proof
      assume N: "N' = 0"
      hence "q' = 0 \<and> r' = 0" unfolding N'_def by (rule z0)
      thus False using ny Pl(2) N by simp
    qed
  qed
  show False
  proof (cases "\<sigma> = 0")
    case True
    hence e: "q * cnj q = r * cnj r" "q' * cnj q' = r' * cnj r'" using rs unfolding \<sigma>_def \<rho>_def by simp_all
    have q0: "q \<noteq> 0" "q' \<noteq> 0" using e N0 unfolding N_def N'_def by auto
    obtain \<theta> where t: "\<theta> * cnj \<theta> = 1" "\<theta> * r = cnj (\<theta> * q)" using conjugating_phase[OF e(1) q0(1)] by blast
    obtain \<theta>' where t': "\<theta>' * cnj \<theta>' = 1" "\<theta>' * r' = cnj (\<theta>' * q')" using conjugating_phase[OF e(2) q0(2)] by blast
    have "even_pair ((1 + 4 * \<tau>) / 5) ((1 - 6 * \<tau>) / 5) (\<theta> * p) (\<theta> * q) (\<theta> * r) (\<theta>' * p') (\<theta>' * q') (\<theta>' * r')"
      using even_pair_of_covariant[OF \<omega> covariant_scale[OF C t(1) t'(1)]] by (simp add: X Y v)
    hence E': "even_pair ((1 + 4 * \<tau>) / 5) ((1 - 6 * \<tau>) / 5) (\<theta> * p) (\<theta> * q) (cnj (\<theta> * q)) (\<theta>' * p') (\<theta>' * q') (cnj (\<theta>' * q'))" unfolding t(2) t'(2) .
    have pr: "\<theta> * p = - (w * (\<theta> * q) + cnj w * cnj (\<theta> * q))" "\<theta>' * p' = - (w * (\<theta>' * q') + cnj w * cnj (\<theta>' * q'))"
      unfolding Pl t(2)[symmetric] t'(2)[symmetric] by algebra+
    have "cnj (\<theta> * p) = \<theta> * p" "cnj (\<theta>' * p') = \<theta>' * p'" unfolding pr by (simp_all add: add.commute)
    from real_pair[OF E' this l'] show False using notkl by blast
  next
    case False
    have "N' = N"
    proof -
      have "\<sigma> * (N' - N) = 0" using g0[of 0] rs unfolding g by algebra
      thus ?thesis using False by simp
    qed
    hence a: "q' * cnj q' = r * cnj r" "r' * cnj r' = q * cnj q" using rs unfolding N_def N'_def \<sigma>_def \<rho>_def by algebra+
    have b: "cnj q * r = cnj q' * r'"
    proof -
      have "\<sigma> * (2 * (cnj q * r - cnj q' * r')) = 0" using g0[of 1] rs unfolding g by algebra
      thus ?thesis using False by simp
    qed
    have "\<exists>c. q' = c * cnj r \<and> r' = c * cnj q"
    proof (cases "r = 0")
      case True
      hence "q' = 0" using a(1) by simp
      moreover have "q \<noteq> 0" using True N0(1) unfolding N_def by auto
      ultimately show ?thesis using True by (intro exI[of _ "r' / cnj q"]) simp
    next
      case False
      have "r * (q' * cnj q - cnj r * r') = 0" using a(1) b by algebra
      hence "q' * cnj q = cnj r * r'" using False by simp
      thus ?thesis using False by (intro exI[of _ "q' / cnj r"]) (simp add: field_simps)
    qed
    then obtain c where c: "q' = c * cnj r" "r' = c * cnj q" by blast
    have c0: "c \<noteq> 0" using N0(2) c unfolding N'_def by auto
    have "p' = c * cnj p" unfolding Pl c by simp algebra
    from reflected_pair[OF E[unfolded c this] c0] show False using N0(1) unfolding N_def by simp
  qed
qed

end

end
