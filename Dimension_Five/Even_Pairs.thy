theory Even_Pairs
  imports "HOL-Analysis.Analysis"
begin

section \<open>Two even vectors in dimension five\<close>

text \<open>Two vectors $(p,q,r,r,q)$ and $(p',q',r',r',q')$.  The equations below say that the symmetric $3\times3$ matrix with
entries $pp'$, $\sqrt2qq'$, $\sqrt2rr'$, $pr'+rp'$, $qr'+rq'$, $pq'+qp'$ is a multiple of a unitary with the factor $\sqrt k$.
The number $l$ is the corresponding quantity for the antisymmetric products.  We show $k=l$.\<close>

definition even_pair :: "real \<Rightarrow> real \<Rightarrow> complex \<Rightarrow> complex \<Rightarrow> complex \<Rightarrow> complex \<Rightarrow> complex \<Rightarrow> complex \<Rightarrow> bool" where
  "even_pair k l p q r p' q' r' \<longleftrightarrow>
     (cmod (p * p'))\<^sup>2 + 2 * (cmod (q * q'))\<^sup>2 + 2 * (cmod (r * r'))\<^sup>2 = k \<and>
     2 * (cmod (q * q'))\<^sup>2 + (cmod (p * r' + r * p'))\<^sup>2 + (cmod (q * r' + r * q'))\<^sup>2 = k \<and>
     2 * (cmod (r * r'))\<^sup>2 + (cmod (q * r' + r * q'))\<^sup>2 + (cmod (p * q' + q * p'))\<^sup>2 = k \<and>
     p * p' * cnj (q * q') + q * q' * cnj (p * r' + r * p') + r * r' * cnj (q * r' + r * q') = 0 \<and>
     p * p' * cnj (r * r') + q * q' * cnj (q * r' + r * q') + r * r' * cnj (p * q' + q * p') = 0 \<and>
     2 * (q * q') * cnj (r * r') + (p * r' + r * p') * cnj (q * r' + r * q') + (q * r' + r * q') * cnj (p * q' + q * p') = 0 \<and>
     (cmod (r * p' - p * r'))\<^sup>2 + (cmod (q * r' - r * q'))\<^sup>2 = l \<and>
     (cmod (p * q' - q * p'))\<^sup>2 + (cmod (q * r' - r * q'))\<^sup>2 = l \<and>
     (r * p' - p * r') * cnj (q * r' - r * q') = (q * r' - r * q') * cnj (p * q' - q * p')"

lemma even_pairD:
  assumes "even_pair k l p q r p' q' r'"
  shows "(cmod (p * p'))\<^sup>2 + 2 * (cmod (q * q'))\<^sup>2 + 2 * (cmod (r * r'))\<^sup>2 = k"
    "2 * (cmod (q * q'))\<^sup>2 + (cmod (p * r' + r * p'))\<^sup>2 + (cmod (q * r' + r * q'))\<^sup>2 = k"
    "2 * (cmod (r * r'))\<^sup>2 + (cmod (q * r' + r * q'))\<^sup>2 + (cmod (p * q' + q * p'))\<^sup>2 = k"
    "p * p' * cnj (q * q') + q * q' * cnj (p * r' + r * p') + r * r' * cnj (q * r' + r * q') = 0"
    "p * p' * cnj (r * r') + q * q' * cnj (q * r' + r * q') + r * r' * cnj (p * q' + q * p') = 0"
    "2 * (q * q') * cnj (r * r') + (p * r' + r * p') * cnj (q * r' + r * q') + (q * r' + r * q') * cnj (p * q' + q * p') = 0"
    "(cmod (r * p' - p * r'))\<^sup>2 + (cmod (q * r' - r * q'))\<^sup>2 = l"
    "(cmod (p * q' - q * p'))\<^sup>2 + (cmod (q * r' - r * q'))\<^sup>2 = l"
    "(r * p' - p * r') * cnj (q * r' - r * q') = (q * r' - r * q') * cnj (p * q' - q * p')"
  using assms unfolding even_pair_def by blast+

lemma cmod2: "complex_of_real ((cmod z)\<^sup>2) = z * cnj z" by (rule complex_norm_square)

text \<open>Both vectors are real for the conjugation $(p,q,r)\mapsto(\bar p,\bar r,\bar q)$.\<close>

lemma real_pair:
  assumes E: "even_pair k l p q (cnj q) p' q' (cnj q')" and p: "cnj p = p" "cnj p' = p'" and l: "l \<noteq> 0"
  shows "k = l"
proof -
  let ?B = "q * q'" and ?m = "p * q' + q * p'" and ?G = "q * cnj q' + cnj q * q'"
  have e1: "2 * (?B * ?B) + 2 * (cnj ?m * ?G) = 0" using even_pairD(6)[OF E] by (simp add: p algebra_simps)
  have e2: "p * p' * cnj ?B + ?B * ?m + cnj ?B * ?G = 0" using even_pairD(4)[OF E] by (simp add: p algebra_simps)
  have Gr: "cnj ?G = ?G" by simp
  have e1': "?B * ?B = - (cnj ?m * ?G)" using e1 by algebra
  have "cnj (?B * ?B) = cnj (- (cnj ?m * ?G))" by (rule arg_cong[OF e1'])
  hence e3: "cnj ?B * cnj ?B = - (?m * ?G)" by (simp only: complex_cnj_mult complex_cnj_minus complex_cnj_cnj Gr)
  have "?m * (?B * cnj ?B - ?G * (p * p' + ?G)) = 0" using e2 e3 by algebra
  moreover have "?m \<noteq> 0"
  proof
    assume m: "?m = 0"
    hence "?B = 0" using e1' by simp
    hence "q = 0 \<or> q' = 0" by simp
    hence "q = 0 \<and> (p = 0 \<or> q' = 0) \<or> q' = 0 \<and> (p' = 0 \<or> q = 0)" using m by auto
    hence "cnj q * p' - p * cnj q' = 0 \<and> q * cnj q' - cnj q * q' = 0" using m by auto
    thus False using even_pairD(7)[OF E] l by simp
  qed
  ultimately have B: "?B * cnj ?B = ?G * (p * p' + ?G)" by simp
  have "complex_of_real k = 2 * (?B * cnj ?B) + cnj ?m * ?m + ?G * ?G"
    unfolding even_pairD(2)[OF E, symmetric] of_real_add of_real_mult cmod2 by (simp add: p algebra_simps)
  moreover have "complex_of_real l = (cnj q * p' - p * cnj q') * (q * p' - p * q') - (q * cnj q' - cnj q * q') * (q * cnj q' - cnj q * q')"
    unfolding even_pairD(7)[OF E, symmetric] of_real_add cmod2 by (simp add: p algebra_simps)
  moreover have "2 * (?B * cnj ?B) + cnj ?m * ?m + ?G * ?G = (cnj q * p' - p * cnj q') * (q * p' - p * q') - (q * cnj q' - cnj q * q') * (q * cnj q' - cnj q * q')"
    using B by (simp add: p) algebra
  ultimately have "complex_of_real k = of_real l" by simp
  thus ?thesis by simp
qed

text \<open>The second vector is the conjugate $(\bar p,\bar r,\bar q)$ of the first one, up to a factor.\<close>

lemma reflected_pair:
  assumes E: "even_pair k l p q r (c * cnj p) (c * cnj r) (c * cnj q)" and c: "c \<noteq> 0"
  shows "q = 0 \<and> r = 0"
proof -
  let ?Q = "(cmod q)\<^sup>2 + (cmod r)\<^sup>2"
  have cc: "c * cnj c \<noteq> 0" using c by simp
  have Q: "complex_of_real ?Q = q * cnj q + r * cnj r" by (simp only: of_real_add cmod2)
  have P: "complex_of_real ((cmod p)\<^sup>2 + ?Q) = p * cnj p + (q * cnj q + r * cnj r)" by (simp only: of_real_add cmod2)
  have "(c * cnj c) * (cnj q * r * of_real ((cmod p)\<^sup>2 + ?Q) + q * cnj r * (cnj p * q + cnj r * p)) = 0"
    using even_pairD(4)[OF E] unfolding P by (simp add: algebra_simps)
  hence "cnj q * r * of_real ((cmod p)\<^sup>2 + ?Q) = - (q * cnj r * (cnj p * q + cnj r * p))" using cc by (simp add: add_eq_0_iff)
  hence "cmod (cnj q * r * of_real ((cmod p)\<^sup>2 + ?Q)) = cmod (q * cnj r * (cnj p * q + cnj r * p))" by (simp only: norm_minus_cancel)
  hence "cmod q * cmod r * ((cmod p)\<^sup>2 + ?Q) = cmod q * cmod r * cmod (cnj p * q + cnj r * p)"
    unfolding norm_mult complex_mod_cnj norm_of_real by simp
  moreover have "cmod (cnj p * q + cnj r * p) \<le> cmod p * cmod q + cmod r * cmod p"
    using norm_triangle_ineq[of "cnj p * q" "cnj r * p"] by (simp add: norm_mult)
  ultimately have "cmod q * cmod r = 0 \<or> (cmod p)\<^sup>2 + ?Q \<le> cmod p * cmod q + cmod r * cmod p" by auto
  moreover have "cmod p * cmod q + cmod r * cmod p \<le> ((cmod p)\<^sup>2 + ?Q) - ((cmod p)\<^sup>2 + ?Q) / 4"
  proof -
    have sq: "12 * (a * b) \<le> 4 * a\<^sup>2 + 9 * b\<^sup>2" for a b :: real
      using zero_le_power2[of "2 * a - 3 * b"] by (simp add: power2_eq_square algebra_simps)
    show ?thesis using sq[of "cmod p" "cmod q"] sq[of "cmod p" "cmod r"] zero_le_power2[of "cmod p"] unfolding mult.commute[of "cmod r" "cmod p"] by argo
  qed
  ultimately have "cmod q * cmod r = 0 \<or> (cmod p)\<^sup>2 + ?Q \<le> ((cmod p)\<^sup>2 + ?Q) - ((cmod p)\<^sup>2 + ?Q) / 4" by linarith
  hence qr: "q = 0 \<or> r = 0"
  proof
    assume "cmod q * cmod r = 0" thus ?thesis by simp
  next
    assume "(cmod p)\<^sup>2 + ?Q \<le> ((cmod p)\<^sup>2 + ?Q) - ((cmod p)\<^sup>2 + ?Q) / 4"
    moreover have "x \<le> x - x / 4 \<Longrightarrow> x \<le> 0" for x :: real by simp
    ultimately have "(cmod p)\<^sup>2 + ?Q \<le> 0" by blast
    hence "(cmod q)\<^sup>2 \<le> 0" using zero_le_power2[of "cmod p"] zero_le_power2[of "cmod r"] by linarith
    thus ?thesis by simp
  qed
  have 6: "(c * cnj c) * (2 * (q * cnj r) * (q * cnj r) + (p * cnj q + r * cnj p) * (q * cnj q + r * cnj r) + (q * cnj q + r * cnj r) * (cnj p * r + cnj q * p)) = 0"
    using even_pairD(6)[OF E] by (simp add: algebra_simps)
  have "p * cnj q * (q * cnj q) = 0 \<and> cnj p * r * (r * cnj r) = 0" using 6 cc qr by auto
  hence "p = 0 \<or> q = 0 \<and> r = 0" by auto
  moreover have False if p0: "p = 0" and n: "\<not> (q = 0 \<and> r = 0)"
  proof -
    have 1: "2 * (cmod (q * (c * cnj r)))\<^sup>2 + 2 * (cmod (r * (c * cnj q)))\<^sup>2 = k" using even_pairD(1)[OF E] by (simp add: p0)
    have k0: "k = 0" using 1 qr by auto
    have "(cmod (q * (c * cnj q) + r * (c * cnj r)))\<^sup>2 = 0" using even_pairD(2)[OF E] k0 qr p0 by auto
    hence "c * (q * cnj q + r * cnj r) = 0" by (simp add: algebra_simps)
    thus False using c n qr by auto
  qed
  ultimately show ?thesis by blast
qed

text \<open>The case $qr'=rq'$.\<close>

lemma two_sums:
  fixes X Y :: complex and e :: real
  assumes 1: "cnj X * cnj Y = - of_real e * (2 * of_real e + X + Y)" and 2: "Re (X + Y) = - e / 2"
  shows "Re (X * cnj Y) = - 3 / 2 * e\<^sup>2"
proof -
  have s: "cnj X + cnj Y = - of_real e - (X + Y)" using 2 by (simp add: complex_eq_iff)
  have "cnj (cnj X * cnj Y) = cnj (- of_real e * (2 * of_real e + X + Y))" by (rule arg_cong[OF 1])
  hence "X * Y = - of_real e * (2 * of_real e + (cnj X + cnj Y))" by (simp add: algebra_simps)
  hence "(X - of_real e) * (Y - of_real e) = 0" unfolding s by (simp add: algebra_simps)
  hence "X = of_real e \<or> Y = of_real e" by simp
  thus ?thesis
  proof
    assume X: "X = of_real e"
    hence Y: "Re Y = - 3 / 2 * e" using 2 by simp
    have "Re (X * cnj Y) = e * Re Y" by (simp add: X)
    thus ?thesis unfolding Y by (simp add: power2_eq_square)
  next
    assume Y: "Y = of_real e"
    hence X: "Re X = - 3 / 2 * e" using 2 by simp
    have "Re (X * cnj Y) = Re X * e" by (simp add: Y)
    thus ?thesis unfolding X by (simp add: power2_eq_square)
  qed
qed

lemma proportional_pair:
  assumes E: "even_pair k l p q r p' (s * q) (s * r)" and l: "l \<noteq> 0"
  shows "k = l"
proof -
  define n where "n = s * p + p'"
  have l1: "(cmod r)\<^sup>2 * (cmod (p' - s * p))\<^sup>2 = l" "(cmod q)\<^sup>2 * (cmod (p' - s * p))\<^sup>2 = l"
  proof -
    have "r * p' - p * (s * r) = r * (p' - s * p)" "p * (s * q) - q * p' = - (q * (p' - s * p))" "q * (s * r) - r * (s * q) = 0" by (simp_all add: algebra_simps)
    thus "(cmod r)\<^sup>2 * (cmod (p' - s * p))\<^sup>2 = l" "(cmod q)\<^sup>2 * (cmod (p' - s * p))\<^sup>2 = l"
      using even_pairD(7,8)[OF E] by (simp_all add: norm_mult power_mult_distrib)
  qed
  define \<rho> where "\<rho> = cmod q"
  have "cmod (p' - s * p) \<noteq> 0" using l l1 by auto
  hence rq: "cmod r = \<rho>" using l1 unfolding \<rho>_def by (metis mult_right_cancel norm_ge_zero power2_eq_iff_nonneg power_eq_0_iff)
  have \<rho>0: "\<rho> \<noteq> 0" using l l1(2) unfolding \<rho>_def by auto
  define a b where "a = q / of_real \<rho>" and "b = r / of_real \<rho>"
  have q: "q = of_real \<rho> * a" and r: "r = of_real \<rho> * b" using \<rho>0 by (simp_all add: a_def b_def)
  have "cmod a = 1" "cmod b = 1" using \<rho>0 rq by (simp_all add: a_def b_def norm_divide \<rho>_def)
  hence ab: "a * cnj a = 1" "b * cnj b = 1" unfolding cmod2[symmetric] by simp_all
  let ?R = "complex_of_real \<rho>"
  have R0: "?R \<noteq> 0" using \<rho>0 by simp
  have S: "p * (s * r) + r * p' = n * r" "p * (s * q) + q * p' = n * q" "q * (s * r) + r * (s * q) = 2 * s * q * r" by (simp_all add: n_def algebra_simps)
  note E' = even_pairD[OF E, unfolded S]
  have 4: "?R * ?R * (p * p' * cnj s * cnj a * cnj a + ?R * (s * cnj n) * a * a * cnj b + 2 * ?R * ?R * (s * cnj s) * b * b * cnj a * cnj b) = 0"
    using E'(4) unfolding q r by (simp add: algebra_simps)
  have 5: "?R * ?R * (p * p' * cnj s * cnj b * cnj b + ?R * (s * cnj n) * b * b * cnj a + 2 * ?R * ?R * (s * cnj s) * a * a * cnj a * cnj b) = 0"
    using E'(5) unfolding q r by (simp add: algebra_simps)
  have 6: "2 * ?R * ?R * ?R * (?R * (s * cnj s) * a * a * cnj b * cnj b + n * cnj s * b * cnj a * cnj b + s * cnj n * a * b * cnj a) = 0"
    using E'(6) unfolding q r by (simp add: algebra_simps)
  define W where "W = s * cnj s"
  define As where "As = p * p' * cnj s"
  have f4: "As + ?R * (s * cnj n) * (a ^ 4 * cnj b) + 2 * ?R * ?R * W * (a * b) = 0"
  proof -
    have "As * cnj a * cnj a + ?R * (s * cnj n) * a * a * cnj b + 2 * ?R * ?R * W * b * b * cnj a * cnj b = 0" using 4 R0 unfolding As_def W_def by simp
    thus ?thesis using ab by algebra
  qed
  have f5: "As + ?R * (s * cnj n) * (b ^ 4 * cnj a) + 2 * ?R * ?R * W * (a * b) = 0"
  proof -
    have "As * cnj b * cnj b + ?R * (s * cnj n) * b * b * cnj a + 2 * ?R * ?R * W * a * a * cnj a * cnj b = 0" using 5 R0 unfolding As_def W_def by simp
    thus ?thesis using ab by algebra
  qed
  have f6: "?R * W * a * a * cnj b * cnj b + n * cnj s * cnj a + s * cnj n * b = 0"
  proof -
    have "?R * W * a * a * cnj b * cnj b + n * cnj s * b * cnj a * cnj b + s * cnj n * a * b * cnj a = 0" using 6 R0 unfolding W_def by simp
    thus ?thesis using ab by algebra
  qed
  have goal: "k = l" if g: "W * (6 * W * ?R * ?R) + 4 * of_real (Re (s * cnj s * cnj s * p' * cnj p)) = 0" and s: "s \<noteq> 0"
  proof -
    have Wr: "W = of_real ((cmod s)\<^sup>2)" unfolding W_def cmod2 ..
    have "W * of_real (Re (cnj s * p' * cnj p)) = of_real (Re (s * cnj s * cnj s * p' * cnj p))"
    proof -
      have "s * cnj s * cnj s * p' * cnj p = of_real ((cmod s)\<^sup>2) * (cnj s * p' * cnj p)" unfolding cmod2 by (simp only: mult.assoc)
      moreover have "complex_of_real c * of_real (Re z) = of_real (Re (of_real c * z))" for c z by (simp add: complex_eq_iff)
      ultimately show ?thesis unfolding Wr by (simp only:)
    qed
    hence "W * (6 * W * ?R * ?R + 4 * of_real (Re (cnj s * p' * cnj p))) = 0"
    proof -
      assume w: "W * of_real (Re (cnj s * p' * cnj p)) = of_real (Re (s * cnj s * cnj s * p' * cnj p))"
      have dist: "W * (A + 4 * z) = W * A + 4 * (W * z)" for A z by (simp add: algebra_simps)
      show ?thesis unfolding dist w by (rule g)
    qed
    hence g': "6 * W * ?R * ?R + 4 * of_real (Re (cnj s * p' * cnj p)) = 0" using s by (simp add: W_def)
    have re: "2 * of_real (Re (cnj s * p' * cnj p)) = cnj s * p' * cnj p + s * cnj p' * p" by (simp add: complex_eq_iff algebra_simps)
    have "complex_of_real k = 6 * W * ?R * ?R * ?R * ?R + n * cnj n * ?R * ?R"
      unfolding E'(2)[symmetric] of_real_add of_real_mult cmod2 unfolding q r W_def using ab by (simp add: mult_ac) algebra
    moreover have "complex_of_real l = ?R * ?R * ((p' - s * p) * cnj (p' - s * p))"
      unfolding l1(2)[symmetric] of_real_mult cmod2[of "p' - s * p"] \<rho>_def[symmetric] by (simp add: power2_eq_square)
    moreover have "(p' - s * p) * cnj (p' - s * p) = n * cnj n + 6 * W * ?R * ?R"
      using g' re unfolding n_def by simp algebra
    ultimately have "complex_of_real k = of_real l" by algebra
    thus ?thesis by simp
  qed
  show ?thesis
  proof (cases "s = 0")
    case True
    have "k = l" using E'(2) l1(1) by (simp add: True norm_mult power_mult_distrib n_def mult.commute)
    thus ?thesis .
  next
    case False
    have n0: "n \<noteq> 0"
    proof
      assume "n = 0"
      hence "?R * W * a * a * cnj b * cnj b = 0" using f6 by simp
      thus False using R0 False ab unfolding W_def by auto
    qed
    have ab5: "a ^ 5 = b ^ 5"
    proof -
      have "?R * (s * cnj n) * (a ^ 4 * cnj b - b ^ 4 * cnj a) = 0" using f4 f5 by algebra
      hence "a ^ 4 * cnj b = b ^ 4 * cnj a" using R0 False n0 by simp
      thus ?thesis using ab by algebra
    qed
    define e where "e = a ^ 3 * cnj b ^ 2"
    have ee: "e * e = a * b" unfolding e_def using ab ab5 by algebra
    have e1: "e * cnj e = 1" unfolding e_def using ab by simp algebra
    define \<epsilon> where "\<epsilon> = (cmod s)\<^sup>2 * \<rho>"
    have \<epsilon>: "complex_of_real \<epsilon> = W * ?R" unfolding \<epsilon>_def W_def of_real_mult cmod2 ..
    define X Y where "X = W * cnj p * e" and "Y = s * cnj p' * e"
    have XY: "X + Y = s * cnj n * e" unfolding X_def Y_def n_def W_def by (simp add: algebra_simps)
    have Wc: "cnj W = W" unfolding W_def by simp
    have "cnj X * cnj Y = - of_real \<epsilon> * (2 * of_real \<epsilon> + X + Y)"
    proof -
      have "cnj X * cnj Y = W * As * cnj (e * e)" unfolding X_def Y_def As_def by (simp add: Wc mult_ac)
      also have "\<dots> = W * As * (cnj a * cnj b)" unfolding ee by simp
      also have "As = - ?R * (a * b) * (s * cnj n * e + 2 * ?R * W)"
      proof -
        have "a ^ 4 * cnj b = a * b * e" unfolding e_def using ab by algebra
        thus ?thesis using f4 by algebra
      qed
      also have "W * (- ?R * (a * b) * (s * cnj n * e + 2 * ?R * W)) * (cnj a * cnj b) = - (W * ?R) * (2 * (W * ?R) + s * cnj n * e)" using ab by algebra
      finally show ?thesis unfolding \<epsilon> XY[symmetric] by (simp add: add.assoc)
    qed
    moreover have "Re (X + Y) = - \<epsilon> / 2"
    proof -
      have "cnj (s * cnj n * e) + s * cnj n * e = - (?R * W)"
      proof -
        have "cnj e = cnj a ^ 3 * b ^ 2" unfolding e_def by simp
        hence "cnj a = a * a * cnj b * cnj b * cnj e" "b = a * a * cnj b * cnj b * e" using ab ab5 unfolding e_def by algebra+
        hence "a * a * cnj b * cnj b * (?R * W + n * cnj s * cnj e + s * cnj n * e) = 0" using f6 by algebra
        hence "?R * W + n * cnj s * cnj e + s * cnj n * e = 0" using ab by auto
        thus ?thesis by (simp add: add_eq_0_iff algebra_simps)
      qed
      hence "complex_of_real (2 * Re (s * cnj n * e)) = - of_real \<epsilon>" unfolding \<epsilon> complex_add_cnj[symmetric] by (simp add: add.commute mult.commute)
      hence "2 * Re (s * cnj n * e) = - \<epsilon>" by (simp only: of_real_minus[symmetric] of_real_eq_iff)
      thus ?thesis unfolding XY by simp
    qed
    ultimately have t: "Re (X * cnj Y) = - 3 / 2 * \<epsilon>\<^sup>2" by (rule two_sums)
    have "X * cnj Y = (e * cnj e) * (s * cnj s * cnj s * p' * cnj p)" unfolding X_def Y_def W_def by (simp add: mult_ac)
    hence "Re (s * cnj s * cnj s * p' * cnj p) = - 3 / 2 * \<epsilon>\<^sup>2" using t unfolding e1 by simp
    hence "4 * complex_of_real (Re (s * cnj s * cnj s * p' * cnj p)) = - 6 * (of_real \<epsilon> * of_real \<epsilon>)" by (simp add: power2_eq_square)
    hence "W * (6 * W * ?R * ?R) + 4 * of_real (Re (s * cnj s * cnj s * p' * cnj p)) = 0" unfolding \<epsilon> by (simp add: mult_ac)
    thus ?thesis using False by (rule goal)
  qed
qed

end
