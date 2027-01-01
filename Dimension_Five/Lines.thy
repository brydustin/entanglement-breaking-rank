theory Lines
  imports Covariant_Pairs "HOL-Library.Numeral_Type"
begin

section \<open>The distribution of two vectors along one line\<close>

text \<open>Two unimodular numbers with these equations satisfy $w_2=\pm w_1^2$ and $w_1^5=\pm1$.\<close>

lemma phases_of_line:
  fixes w1 w2 :: complex and r1 r2 M \<kappa> :: real
  assumes w: "w1 * cnj w1 = 1" "w2 * cnj w2 = 1" and \<kappa>: "\<kappa> \<noteq> 0"
    and 1: "w1 * of_real r1 + w2 * cnj w1 * of_real M = of_real \<kappa> * (cnj w2 * cnj w2)"
    and 2: "w2 * of_real r2 + cnj w1 * cnj w2 * of_real M = of_real \<kappa> * (w1 * w1)"
  shows "\<exists>v u :: real. (v = 1 \<or> v = - 1) \<and> (u = 1 \<or> u = - 1) \<and> w2 = of_real v * (w1 * w1) \<and> w1 ^ 5 = of_real u"
proof -
  define u where "u = w1 * w2 * w2"
  define v where "v = w2 * cnj w1 * cnj w1"
  have uu: "u * cnj u = 1" "v * cnj v = 1" unfolding u_def v_def using w by (simp, algebra)+
  have e1: "of_real r1 + v * of_real M = of_real \<kappa> * cnj u"
  proof -
    have "cnj w1 * (w1 * of_real r1 + w2 * cnj w1 * of_real M) = cnj w1 * (of_real \<kappa> * (cnj w2 * cnj w2))" unfolding 1 ..
    thus ?thesis unfolding u_def v_def using w by simp algebra
  qed
  have e2: "of_real r2 + cnj u * of_real M = of_real \<kappa> * cnj v"
  proof -
    have "cnj w2 * (w2 * of_real r2 + cnj w1 * cnj w2 * of_real M) = cnj w2 * (of_real \<kappa> * (w1 * w1))" unfolding 2 ..
    thus ?thesis unfolding u_def v_def using w by simp algebra
  qed
  have "Im v * M = - \<kappa> * Im u" using arg_cong[OF e1, of Im] by simp
  moreover have "Im u * M = \<kappa> * Im v" using arg_cong[OF e2, of Im] by simp
  ultimately have "Im v * (M * M + \<kappa> * \<kappa>) = 0" by algebra
  moreover have "0 < \<kappa> * \<kappa>" using \<kappa> by (auto simp: zero_less_mult_iff)
  hence "M * M + \<kappa> * \<kappa> \<noteq> 0" using zero_le_square[of M] by linarith
  ultimately have iv: "Im v = 0" using \<kappa> by auto
  moreover have "Im v * M = - \<kappa> * Im u" using arg_cong[OF e1, of Im] by simp
  ultimately have iu: "Im u = 0" using \<kappa> by simp
  have sq: "Re z = 1 \<or> Re z = - 1" if "z * cnj z = 1" "Im z = 0" for z
  proof -
    have "Re z * Re z = 1" using arg_cong[OF that(1), of Re] that(2) by simp
    thus ?thesis by (simp add: square_eq_1_iff)
  qed
  have v: "v = of_real (Re v)" and u: "u = of_real (Re u)" using iv iu by (simp_all add: complex_eq_iff)
  have w2: "w2 = v * (w1 * w1)" unfolding v_def using w by algebra
  have v2: "v * v = 1" using uu(2) v by (metis complex_cnj_complex_of_real)
  have "w1 ^ 5 = u" unfolding u_def w2 using v2 by algebra
  thus ?thesis using sq[OF uu(1) iu] sq[OF uu(2) iv] w2 u v by metis
qed

lemma UNIV_five: "(UNIV :: 5 set) = {0, 1, 2, 3, 4}"
proof -
  have "card {0, 1, 2, 3, 4 :: 5} = CARD(5)" by simp
  hence "{0, 1, 2, 3, 4 :: 5} = UNIV" by (intro card_subset_eq) simp_all
  thus ?thesis ..
qed

lemma sum_five: "(\<Sum>u\<in>(UNIV :: 5 set). f u) = f 0 + f 1 + f 2 + f 3 + f 4"
  unfolding UNIV_five by (subst sum.insert, simp, simp)+ (simp add: add_ac)

lemma phase_split:
  fixes a b c c' :: complex
  assumes ab: "a * cnj b = of_real \<tau>" and \<tau>: "\<tau> = t / (5 + t)" and t0: "t \<noteq> 0" and dt: "0 < 5 + t"
    and abc: "a * b = of_real t * (c * c')" and c: "(5 + t) * (cmod c)\<^sup>2 = 1"
  shows "\<exists>w \<zeta>. \<exists>\<rho> \<rho>' :: real. w * cnj w = 1 \<and> a = w * of_real \<rho> \<and> b = w * of_real \<rho>' \<and> c = w * \<zeta> \<and> c' = w * cnj \<zeta> \<and>
    \<rho> * \<rho>' = \<tau> \<and> \<zeta> * cnj \<zeta> = of_real (1 / (5 + t))"
proof -
  have \<tau>0: "\<tau> \<noteq> 0" using \<tau> t0 dt by simp
  have a0: "a \<noteq> 0" using ab \<tau>0 by auto
  define w where "w = a / of_real (cmod a)"
  have w: "w * cnj w = 1" using a0 complex_norm_square[of a] by (simp add: w_def power2_eq_square)
  have a: "a = w * of_real (cmod a)" using a0 by (simp add: w_def)
  define \<zeta> where "\<zeta> = cnj w * c"
  have c1: "c = w * \<zeta>" unfolding \<zeta>_def using w by algebra
  have cc: "c * cnj c = of_real (1 / (5 + t))"
  proof -
    have "(cmod c)\<^sup>2 = 1 / (5 + t)" using c dt by (simp add: field_simps)
    thus ?thesis using complex_norm_square[of c] by metis
  qed
  have zz: "\<zeta> * cnj \<zeta> = of_real (1 / (5 + t))"
  proof -
    have "\<zeta> * cnj \<zeta> = (w * cnj w) * (c * cnj c)" unfolding \<zeta>_def by (simp add: mult_ac)
    thus ?thesis unfolding w cc by simp
  qed
  have "cnj (a * cnj b) = of_real \<tau>" unfolding ab by simp
  hence ab': "cnj w * b * of_real (cmod a) = of_real \<tau>" by (subst (asm) a) (simp add: mult_ac)
  have n0: "complex_of_real (cmod a) \<noteq> 0" using a0 by simp
  have b: "b = w * of_real (\<tau> / cmod a)"
  proof -
    have "w * (cnj w * b * of_real (cmod a)) = w * of_real \<tau>" unfolding ab' ..
    hence "(w * cnj w) * (b * of_real (cmod a)) = w * of_real \<tau>" by (simp only: mult_ac)
    hence "b * of_real (cmod a) = w * of_real \<tau>" unfolding w by simp
    thus ?thesis using n0 by (simp add: field_simps)
  qed
  have "c' = w * cnj \<zeta>"
  proof -
    have "of_real t * (c * c') = w * w * of_real \<tau>" unfolding abc[symmetric] by (subst a, subst b) (use n0 in \<open>simp add: field_simps\<close>)
    also have "complex_of_real \<tau> = of_real t * (\<zeta> * cnj \<zeta>)" unfolding zz \<tau> by simp
    finally have "of_real t * (c * c') = of_real t * (w * w * (\<zeta> * cnj \<zeta>))" by (simp only: mult_ac)
    hence "c * c' = w * w * (\<zeta> * cnj \<zeta>)" using t0 by simp
    hence "c * (c' - w * cnj \<zeta>) = 0" unfolding c1 by (simp add: algebra_simps)
    moreover have "c \<noteq> 0" using c by auto
    ultimately show ?thesis by simp
  qed
  moreover have "cmod a * (\<tau> / cmod a) = \<tau>" using a0 by simp
  ultimately show ?thesis using w a b c1 zz by blast
qed

lemma p5: "prime CARD(5)" by simp

context
  fixes \<omega> :: "5 \<Rightarrow> complex"
  assumes \<omega>: "clock \<omega>"
begin

lemmas c5 = clock_facts[OF p5 \<omega>]

lemma fifth_root: "z ^ 5 = 1 \<Longrightarrow> \<exists>c. z = \<omega> c"
proof -
  assume "z ^ 5 = 1"
  hence "z \<in> {z. z ^ 5 = 1}" by simp
  also have "{z :: complex. z ^ 5 = 1} = {exp (2 * of_real pi * \<i> * of_nat j / of_nat 5) | j. j < 5}" by (rule complex_roots_unity) simp
  finally obtain j :: nat where "z = exp (2 * of_real pi * \<i> * of_nat j / of_nat 5)" by blast
  moreover have "\<omega> (of_nat j) = cis (2 * pi * real j / 5)" using \<omega> unfolding clock_def by simp
  ultimately show ?thesis by (intro exI[of _ "of_nat j"]) (simp add: cis_conv_exp mult_ac)
qed

lemma fourier_inversion:
  assumes "\<And>k. (\<Sum>u\<in>UNIV. \<omega> (k * u) * g u) = 0" shows "g s = 0"
proof -
  have w: "\<omega> (k * (- s)) * \<omega> (k * u) = \<omega> (k * (u - s))" for k u
    unfolding c5(1)[symmetric] by (rule arg_cong[of _ _ \<omega>]) (simp add: algebra_simps)
  have "0 = (\<Sum>k\<in>UNIV. \<omega> (k * (- s)) * (\<Sum>u\<in>UNIV. \<omega> (k * u) * g u))" unfolding assms by simp
  also have "\<dots> = (\<Sum>u\<in>UNIV. \<Sum>k\<in>UNIV. \<omega> (k * (u - s)) * g u)"
    unfolding sum_distrib_left mult.assoc[symmetric] w by (rule sum.swap)
  also have "\<dots> = (\<Sum>u\<in>UNIV. if u = s then 5 * g u else 0)"
    unfolding sum_distrib_right[symmetric] sum_clock[OF p5 \<omega>] by (intro sum.cong refl) simp
  finally show ?thesis by simp
qed

lemma line_convolution:
  "(\<Sum>k\<in>UNIV. (\<Sum>u\<in>UNIV. \<omega> (k * u) * \<alpha> u) * (\<Sum>v\<in>UNIV. \<omega> ((m - k) * v) * \<beta> v)) = 5 * (\<Sum>u\<in>UNIV. \<omega> (m * u) * (\<alpha> u * \<beta> u))"
proof -
  have w: "\<omega> (k * u) * \<omega> ((m - k) * v) = \<omega> (m * v) * \<omega> (k * (u - v))" for k u v
    unfolding c5(1)[symmetric] by (rule arg_cong[of _ _ \<omega>]) (simp add: algebra_simps)
  have "(\<Sum>k\<in>UNIV. (\<Sum>u\<in>UNIV. \<omega> (k * u) * \<alpha> u) * (\<Sum>v\<in>UNIV. \<omega> ((m - k) * v) * \<beta> v))
      = (\<Sum>k\<in>UNIV. \<Sum>u\<in>UNIV. \<Sum>v\<in>UNIV. \<omega> (k * (u - v)) * (\<omega> (m * v) * \<alpha> u * \<beta> v))"
  proof (intro sum.cong refl)
    fix k
    have "\<omega> (k * u) * \<alpha> u * (\<omega> ((m - k) * v) * \<beta> v) = \<omega> (k * (u - v)) * (\<omega> (m * v) * \<alpha> u * \<beta> v)" for u v
    proof -
      have "\<omega> (k * u) * \<alpha> u * (\<omega> ((m - k) * v) * \<beta> v) = (\<omega> (k * u) * \<omega> ((m - k) * v)) * (\<alpha> u * \<beta> v)" by (simp only: mult_ac)
      thus ?thesis unfolding w by (simp only: mult_ac)
    qed
    thus "(\<Sum>u\<in>UNIV. \<omega> (k * u) * \<alpha> u) * (\<Sum>v\<in>UNIV. \<omega> ((m - k) * v) * \<beta> v) = (\<Sum>u\<in>UNIV. \<Sum>v\<in>UNIV. \<omega> (k * (u - v)) * (\<omega> (m * v) * \<alpha> u * \<beta> v))"
      unfolding sum_product by (simp only:)
  qed
  also have "\<dots> = (\<Sum>u\<in>UNIV. \<Sum>v\<in>UNIV. \<Sum>k\<in>UNIV. \<omega> (k * (u - v)) * (\<omega> (m * v) * \<alpha> u * \<beta> v))" by (rule sum_rotate)
  also have "\<dots> = (\<Sum>u\<in>UNIV. \<Sum>v\<in>UNIV. if v = u then 5 * (\<omega> (m * v) * \<alpha> u * \<beta> v) else 0)"
    unfolding sum_distrib_right[symmetric] sum_clock[OF p5 \<omega>] by (intro sum.cong refl) auto
  finally show ?thesis by (simp add: sum_distrib_left mult_ac)
qed

lemma powers:
  fixes z :: complex
  assumes z_def: "z = \<omega> b"
  shows "\<omega> (b * 0) = 1" "\<omega> (b * 1) = z" "\<omega> (b * 2) = z ^ 2" "\<omega> (b * 3) = z ^ 3" "\<omega> (b * 4) = z ^ 4" "z ^ 5 = 1" "cnj z = z ^ 4"
proof -
  have f: "(5 :: 5) = 0" by simp
  have m: "\<omega> (b * of_nat n) = z ^ n" for n by (induction n) (simp_all add: c5(1,3) z_def distrib_left mult.commute)
  show "\<omega> (b * 0) = 1" "\<omega> (b * 1) = z" "\<omega> (b * 2) = z ^ 2" "\<omega> (b * 3) = z ^ 3" and 4: "\<omega> (b * 4) = z ^ 4" and 5: "z ^ 5 = 1"
    using m[of 0] m[of 1] m[of 2] m[of 3] m[of 4] m[of 5] c5(3) f by simp_all
  have n: "- b = b * 4"
  proof -
    have "b * 4 = b * 5 - b" by (simp add: algebra_simps)
    thus ?thesis unfolding f by simp
  qed
  show "cnj z = z ^ 4" unfolding z_def cnj_clock[OF p5 \<omega>] n using 4 unfolding z_def .
qed

text \<open>The two values of $2\cos(2\pi j/5)$.\<close>

lemma golden_sums: "(\<omega> 1 + \<omega> 4) + (\<omega> 2 + \<omega> 3) = - 1" "\<omega> 1 + \<omega> 4 \<noteq> \<omega> 2 + \<omega> 3"
proof -
  have "1 + \<omega> 1 + \<omega> 2 + \<omega> 3 + \<omega> 4 = 0" using sum_clock[OF p5 \<omega>, of 1] unfolding sum_five by (simp add: c5(3))
  thus 1: "(\<omega> 1 + \<omega> 4) + (\<omega> 2 + \<omega> 3) = - 1" by algebra
  have p: "\<omega> 2 = \<omega> 1 ^ 2" "\<omega> 3 = \<omega> 1 ^ 3" "\<omega> 4 = \<omega> 1 ^ 4" "\<omega> 1 ^ 5 = 1" using powers[OF refl, of 1] by simp_all
  show "\<omega> 1 + \<omega> 4 \<noteq> \<omega> 2 + \<omega> 3"
  proof
    assume e: "\<omega> 1 + \<omega> 4 = \<omega> 2 + \<omega> 3"
    have "(\<omega> 1 + \<omega> 4) * (\<omega> 1 + \<omega> 4) = (\<omega> 2 + \<omega> 3) + 2" unfolding p(1-3) using p(4) by algebra
    hence "(5 :: complex) = 0" using 1 e by algebra
    thus False by simp
  qed
qed

lemma residues: "(1 :: 5) - 0 = 1" "(1 :: 5) - 1 = 0" "(1 :: 5) - 2 = 4" "(1 :: 5) - 3 = 3" "(1 :: 5) - 4 = 2"
  "(2 :: 5) - 0 = 2" "(2 :: 5) - 1 = 1" "(2 :: 5) - 2 = 0" "(2 :: 5) - 3 = 4" "(2 :: 5) - 4 = 3"
  "- (0 :: 5) = 0" "- (1 :: 5) = 4" "- (2 :: 5) = 3" "- (3 :: 5) = 2" "- (4 :: 5) = 1"
  by simp_all

text \<open>For the line of $Z$ the numbers $\langle v,Z^kv'\rangle$ with $v,v'\in\{x,y\}$ are $\omega^{kc}$ times the entries of a
Hermitian matrix.\<close>

lemma line_phase:
  assumes C: "covariant_pair \<omega> \<tau> x y" and \<tau>: "\<tau> = t / (5 + t)" and t0: "t \<noteq> 0" and tb: "- 1 < t" "t < 1"
  shows "\<exists>c. \<forall>k\<in>{1, 2}. \<forall>v\<in>{x, y}. \<forall>v'\<in>{x, y}. \<omega> (- (k * c)) * cinner v (weyl \<omega> (0, k) v') = cnj (\<omega> (- (k * c)) * cinner v' (weyl \<omega> (0, k) v))"
proof -
  define B where "B k v v' = cinner v (weyl \<omega> (0, k) v')" for k v v'
  have dt: "0 < 5 + t" and dt': "0 < real CARD(5) + t" and t2: "t\<^sup>2 \<noteq> 1" using tb by (auto simp: power2_eq_1_iff)
  have \<tau>': "\<tau> = t / (real CARD(5) + t)" using \<tau> by simp
  note O = covariant_overlaps[OF p5 \<omega> C \<tau>' dt' t0 t2]
  have Bs: "B k v v' = (\<Sum>u\<in>UNIV. \<omega> (k * u) * (cnj (v $ u) * v' $ u))" for k v v' unfolding B_def weyl_inner[OF p5 \<omega>] by simp
  have Bc: "B (- k) v v' = cnj (B k v' v)" for k v v'
    unfolding Bs cnj_sum complex_cnj_mult cnj_clock[OF p5 \<omega>] complex_cnj_cnj by (intro sum.cong refl) (simp add: mult.commute)
  have conv: "(\<Sum>k\<in>UNIV. B k x x * B (m - k) y y) = (\<Sum>k\<in>UNIV. B k x y * B (m - k) y x)" for m
    unfolding Bs line_convolution by (simp add: mult_ac)
  define z where "z = cinner x y"
  have B0: "B 0 x x = 1" "B 0 y y = 1" "B 0 x y = z" "B 0 y x = cnj z"
  proof -
    show "B 0 x x = 1" "B 0 y y = 1" using C unfolding B_def weyl_zero[OF p5 \<omega>, unfolded zero_prod_def] covariant_pair_def by blast+
    show "B 0 x y = z" unfolding B_def weyl_zero[OF p5 \<omega>, unfolded zero_prod_def] z_def ..
    show "B 0 y x = cnj z" unfolding B_def weyl_zero[OF p5 \<omega>, unfolded zero_prod_def] z_def by (rule cinner_commute)
  qed
  have B34: "B 3 v v' = cnj (B 2 v' v)" "B 4 v v' = cnj (B 1 v' v)" for v v' using Bc[of 2 v v'] Bc[of 1 v v'] by (simp_all add: residues)
  have split: "\<exists>w \<zeta>. \<exists>\<rho> \<rho>' :: real. w * cnj w = 1 \<and> B k x x = w * of_real \<rho> \<and> B k y y = w * of_real \<rho>' \<and> B k x y = w * \<zeta> \<and> B k y x = w * cnj \<zeta> \<and>
      \<rho> * \<rho>' = \<tau> \<and> \<zeta> * cnj \<zeta> = of_real (1 / (5 + t))" if k: "k \<noteq> 0" for k
  proof -
    have g: "(0, k) \<noteq> (0 :: 5 \<times> 5)" using k by (simp add: zero_prod_def)
    show ?thesis unfolding B_def
    proof (rule phase_split[OF _ \<tau> t0 dt])
      show "cinner x (weyl \<omega> (0, k) x) * cnj (cinner y (weyl \<omega> (0, k) y)) = of_real \<tau>" using C g unfolding covariant_pair_def by blast
      show "cinner x (weyl \<omega> (0, k) x) * cinner y (weyl \<omega> (0, k) y) = of_real t * (cinner x (weyl \<omega> (0, k) y) * cinner y (weyl \<omega> (0, k) x))" by (rule O(4)[OF g])
      show "(5 + t) * (cmod (cinner x (weyl \<omega> (0, k) y)))\<^sup>2 = 1" using O(2)[OF g] by simp
    qed
  qed
  obtain w1 \<zeta>1 and \<rho>1 \<rho>1' :: real where 1: "w1 * cnj w1 = 1" "B 1 x x = w1 * of_real \<rho>1" "B 1 y y = w1 * of_real \<rho>1'" "B 1 x y = w1 * \<zeta>1" "B 1 y x = w1 * cnj \<zeta>1"
    "\<rho>1 * \<rho>1' = \<tau>" "\<zeta>1 * cnj \<zeta>1 = of_real (1 / (5 + t))" using split[of 1] by auto
  obtain w2 \<zeta>2 and \<rho>2 \<rho>2' :: real where 2: "w2 * cnj w2 = 1" "B 2 x x = w2 * of_real \<rho>2" "B 2 y y = w2 * of_real \<rho>2'" "B 2 x y = w2 * \<zeta>2" "B 2 y x = w2 * cnj \<zeta>2"
    "\<rho>2 * \<rho>2' = \<tau>" "\<zeta>2 * cnj \<zeta>2 = of_real (1 / (5 + t))" using split[of 2] by auto
  define \<kappa> where "\<kappa> = 1 / (5 + t) - \<tau>"
  have \<kappa>: "\<kappa> \<noteq> 0" using dt tb by (simp add: \<kappa>_def \<tau> diff_divide_distrib[symmetric])
  define M where "M = \<rho>1 * \<rho>2' + \<rho>1' * \<rho>2 - 2 * Re (\<zeta>1 * cnj \<zeta>2)"
  have M: "complex_of_real M = of_real \<rho>1 * of_real \<rho>2' + of_real \<rho>1' * of_real \<rho>2 - \<zeta>1 * cnj \<zeta>2 - \<zeta>2 * cnj \<zeta>1"
    by (simp add: M_def complex_eq_iff algebra_simps)
  have K1: "complex_of_real \<kappa> = \<zeta>1 * cnj \<zeta>1 - of_real \<rho>1 * of_real \<rho>1'" and K2: "complex_of_real \<kappa> = \<zeta>2 * cnj \<zeta>2 - of_real \<rho>2 * of_real \<rho>2'"
    unfolding 1(7) 2(7) of_real_mult[symmetric] 1(6) 2(6) by (simp_all add: \<kappa>_def)
  define r1 where "r1 = \<rho>1 + \<rho>1' - 2 * Re (z * cnj \<zeta>1)"
  define r2 where "r2 = \<rho>2 + \<rho>2' - 2 * Re (z * cnj \<zeta>2)"
  have r: "complex_of_real r1 = of_real \<rho>1 + of_real \<rho>1' - z * cnj \<zeta>1 - cnj z * \<zeta>1" "complex_of_real r2 = of_real \<rho>2 + of_real \<rho>2' - z * cnj \<zeta>2 - cnj z * \<zeta>2"
    by (simp_all add: r1_def r2_def complex_eq_iff algebra_simps)
  have e1: "w1 * of_real r1 + w2 * cnj w1 * of_real M = of_real \<kappa> * (cnj w2 * cnj w2)"
  proof -
    have "B 1 y y + B 1 x x + B 2 x x * cnj (B 1 y y) + cnj (B 2 x x) * cnj (B 2 y y) + cnj (B 1 x x) * B 2 y y
        = z * B 1 y x + B 1 x y * cnj z + B 2 x y * cnj (B 1 x y) + cnj (B 2 y x) * cnj (B 2 x y) + cnj (B 1 y x) * B 2 y x"
      using conv[of 1] unfolding sum_five residues B34 B0 by simp
    thus ?thesis unfolding 1(2-5) 2(2-5) r M K2 by (simp add: algebra_simps)
  qed
  have e2: "w2 * of_real r2 + cnj w1 * cnj w2 * of_real M = of_real \<kappa> * (w1 * w1)"
  proof -
    have "B 2 y y + B 1 x x * B 1 y y + B 2 x x + cnj (B 2 x x) * cnj (B 1 y y) + cnj (B 1 x x) * cnj (B 2 y y)
        = z * B 2 y x + B 1 x y * B 1 y x + B 2 x y * cnj z + cnj (B 2 y x) * cnj (B 1 x y) + cnj (B 1 y x) * cnj (B 2 x y)"
      using conv[of 2] unfolding sum_five residues B34 B0 by simp
    thus ?thesis unfolding 1(2-5) 2(2-5) r M K1 by (simp add: algebra_simps)
  qed
  obtain v u :: real where vu: "v = 1 \<or> v = - 1" "u = 1 \<or> u = - 1" and w2: "w2 = of_real v * (w1 * w1)" and w1: "w1 ^ 5 = of_real u"
    using phases_of_line[OF 1(1) 2(1) \<kappa> e1 e2] by blast
  have uu: "complex_of_real u * of_real u = 1" using vu(2) by auto
  have "(of_real u * w1) ^ 5 = (1 :: complex)" unfolding power_mult_distrib w1 using vu(2) by auto
  then obtain c where c: "of_real u * w1 = \<omega> c" using fifth_root by blast
  have w1': "w1 = of_real u * \<omega> c" unfolding c[symmetric] mult.assoc[symmetric] uu by simp
  have w2': "w2 = of_real v * \<omega> (2 * c)"
  proof -
    have "\<omega> (2 * c) = \<omega> c * \<omega> c" unfolding c5(1)[symmetric] by simp
    have "(of_real u * \<omega> c) * (of_real u * \<omega> c) = (complex_of_real u * of_real u) * (\<omega> c * \<omega> c)" by (simp only: mult_ac)
    thus ?thesis unfolding w2 w1' \<open>\<omega> (2 * c) = \<omega> c * \<omega> c\<close> uu by simp
  qed
  have inv: "\<omega> (- a) * (of_real s * \<omega> a) = of_real s" for a s using c5(1)[of "- a" a] c5(3) by (simp add: mult_ac)
  have H1: "\<omega> (- (1 * c)) * (w1 * q) = of_real u * q" and H2: "\<omega> (- (2 * c)) * (w2 * q) = of_real v * q" for q
    unfolding w1' w2' mult.assoc[symmetric] using inv[of c u] inv[of "2 * c" v] by (simp_all add: mult.assoc[symmetric])
  show ?thesis unfolding B_def[symmetric]
  proof (intro exI[of _ c] ballI)
    fix k v0 v' assume "k \<in> {1 :: 5, 2}" "v0 \<in> {x, y}" "v' \<in> {x, y}"
    thus "\<omega> (- (k * c)) * B k v0 v' = cnj (\<omega> (- (k * c)) * B k v' v0)"
      by (elim insertE emptyE) (simp_all only: 1(2-5) 2(2-5) H1 H2 complex_cnj_mult complex_cnj_complex_of_real complex_cnj_cnj)
  qed
qed

lemma symmetric_line:
  assumes "\<forall>k\<in>{1, 2}. \<forall>v\<in>{x, y}. \<forall>v'\<in>{x, y}. \<omega> (- (k * c)) * cinner v (weyl \<omega> (0, k) v') = cnj (\<omega> (- (k * c)) * cinner v' (weyl \<omega> (0, k) v))"
    and v: "v \<in> {x, y}" "v' \<in> {x, y}"
  shows "cnj (weyl \<omega> (- c, b) v $ (- u)) * weyl \<omega> (- c, b) v' $ (- u) = cnj (weyl \<omega> (- c, b) v $ u) * weyl \<omega> (- c, b) v' $ u"
proof -
  define B where "B k v v' = cinner (weyl \<omega> (- c, b) v) (weyl \<omega> (0, k) (weyl \<omega> (- c, b) v'))" for k v v'
  have Bw: "B k v v' = \<omega> (- (k * c)) * cinner v (weyl \<omega> (0, k) v')" for k v v'
    unfolding B_def weyl_commute[OF p5 \<omega>, of "(0, k)" "(- c, b)"] cinner_scale_right weyl_isometry[OF p5 \<omega>] by (simp add: symplectic_def)
  define f where "f w w' i = cnj (weyl \<omega> (- c, b) w $ i) * weyl \<omega> (- c, b) w' $ i" for w w' i
  have Bs: "B k v v' = (\<Sum>u\<in>UNIV. \<omega> (k * u) * f v v' u)" for k v v' unfolding B_def weyl_inner[OF p5 \<omega>] f_def by simp
  have Bc: "B (- k) v v' = cnj (B k v' v)" for k v v'
    unfolding Bs cnj_sum complex_cnj_mult cnj_clock[OF p5 \<omega>] f_def complex_cnj_cnj by (intro sum.cong refl) (simp add: mult.commute)
  have h: "B k v v' = cnj (B k v' v)" if "v \<in> {x, y}" "v' \<in> {x, y}" for k v v'
  proof -
    have 12: "B k v v' = cnj (B k v' v)" if "k \<in> {1, 2}" "v \<in> {x, y}" "v' \<in> {x, y}" for k v v' unfolding Bw using assms(1) that by blast
    have "k \<in> {0, 1, 2, 3, 4}" using UNIV_five by blast
    thus ?thesis
    proof (elim insertE emptyE)
      assume k: "k = 0" show ?thesis using Bc[of 0 v v'] unfolding k minus_zero .
    next
      assume k: "k = 3" have "B 3 v v' = cnj (B 2 v' v)" "B 3 v' v = cnj (B 2 v v')" using Bc[of 2] by (simp_all add: residues)
      thus ?thesis unfolding k using 12[of 2 v v'] that by (simp only: insertI1 insertI2 complex_cnj_cnj simp_thms)
    next
      assume k: "k = 4" have "B 4 v v' = cnj (B 1 v' v)" "B 4 v' v = cnj (B 1 v v')" using Bc[of 1] by (simp_all add: residues)
      thus ?thesis unfolding k using 12[of 1 v v'] that by (simp only: insertI1 complex_cnj_cnj simp_thms)
    next
      assume k: "k = 1" show ?thesis unfolding k by (rule 12[OF _ that]) simp
    next
      assume k: "k = 2" show ?thesis unfolding k by (rule 12[OF _ that]) simp
    qed
  qed
  have "f v v' (- u) - f v v' u = 0"
  proof (rule fourier_inversion)
    fix k
    have "bij (uminus :: 5 \<Rightarrow> 5)" by (rule bij_betw_byWitness[where f' = uminus]) auto
    hence "(\<Sum>u\<in>UNIV. \<omega> (k * (- (- u))) * f v v' (- u)) = (\<Sum>u\<in>UNIV. \<omega> (k * (- u)) * f v v' u)" by (rule sum.reindex_bij_betw)
    also have "\<dots> = B (- k) v v'" unfolding Bs by simp
    also have "\<dots> = B k v v'" unfolding Bc using h[OF v] by simp
    finally show "(\<Sum>u\<in>UNIV. \<omega> (k * u) * (f v v' (- u) - f v v' u)) = 0" unfolding Bs right_diff_distrib sum_subtractf by simp
  qed
  thus ?thesis by (simp add: f_def)
qed

end

end
