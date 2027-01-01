theory Twelve_Planes
  imports Four_Planes
begin

subsection \<open>Step 5: twelve further planes do not exist\<close>

text \<open>The normal form of a plane that is orthogonal to $v$.  The two pairs are $\{1,b\}$ and
$\{c,d\}$, the sign is $\theta$, and $E$ and $G$ are the squares $\epsilon_1^2$ and $\epsilon_c^2$ divided
by $h_0^2$.  The number $U+iV_\theta$ is orthogonal to $E$, and $U+iV_{-\theta}$ is orthogonal to $G$.\<close>

definition line_vector :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> complex" where
  "line_vector \<mu> \<rho> \<rho>' \<theta> = Complex (1 - \<mu>\<^sup>2 - \<rho> * \<rho>') (\<mu> * (\<rho>' - \<rho>) + \<theta> * (\<rho> + \<rho>'))"

definition far_shape :: "(4 \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> complex \<Rightarrow> (real \<Rightarrow> complex) \<Rightarrow> complex ^ 'd \<Rightarrow> complex ^ 'd \<Rightarrow> 4 \<Rightarrow> 4 \<Rightarrow> 4 \<Rightarrow> real \<Rightarrow> complex \<Rightarrow> complex \<Rightarrow> bool" where
  "far_shape w h D x y b c d \<theta> E G \<longleftrightarrow> pairing b c d \<and> \<theta> * \<theta> = 1 \<and> E * cnj E = 1 \<and> G * cnj G = 1 \<and>
     Re (cnj E * D \<theta>) = 0 \<and> Re (cnj G * D (- \<theta>)) = 0 \<and>
     cinner (w 1) x = q3 * h\<^sup>2 * E \<and> cinner (w b) x = - (q3 * h\<^sup>2 * E) \<and> cinner (w c) x = q3 * h\<^sup>2 * G \<and> cinner (w d) x = - (q3 * h\<^sup>2 * G) \<and>
     cinner (w 1) y = (1 + of_real \<theta> * h * (1 + E)) / 3 \<and> cinner (w b) y = (1 + of_real \<theta> * h * (1 - E)) / 3 \<and>
     cinner (w c) y = (1 - of_real \<theta> * h * (1 + G)) / 3 \<and> cinner (w d) y = (1 - of_real \<theta> * h * (1 - G)) / 3"

lemma four_planes_products:
  fixes w :: "4 \<Rightarrow> complex ^ 'd::finite"
  assumes X: "\<And>x y. cinner x y = 3 / 4 * (\<Sum>a\<in>UNIV. cinner x (w a) * cinner (w a) y)" and P: "pairing b c d"
  shows "cinner x y = 3 / 4 * (cnj (cinner (w 1) x) * cinner (w 1) y + cnj (cinner (w b) x) * cinner (w b) y
      + cnj (cinner (w c) x) * cinner (w c) y + cnj (cinner (w d) x) * cinner (w d) y)"
proof -
  have c: "cinner x (w a) = cnj (cinner (w a) x)" for a by (rule cinner_commute)
  show ?thesis unfolding X[of x y] sum_pairing[OF P] c ..
qed

lemma unit_real_multiple:
  assumes "E * cnj E = 1" "E' * cnj E' = 1" "Re (cnj E * z) = 0" "Re (cnj E' * z) = 0" "z \<noteq> 0"
  shows "E' = E \<or> E' = - E"
proof -
  have n: "(Re E)\<^sup>2 + (Im E)\<^sup>2 = 1" "(Re E')\<^sup>2 + (Im E')\<^sup>2 = 1"
    using arg_cong[OF assms(1), of Re] arg_cong[OF assms(2), of Re] by (simp_all add: power2_eq_square)
  have z: "Re E * Re z + Im E * Im z = 0" "Re E' * Re z + Im E' * Im z = 0" using assms(3,4) by simp_all
  define D where "D = Re E * Im E' - Im E * Re E'"
  have "D * Re z = 0" "D * Im z = 0" unfolding D_def using z by algebra+
  hence D: "D = 0" using assms(5) by (auto simp: complex_eq_iff)
  define t where "t = Re E * Re E' + Im E * Im E'"
  have "t\<^sup>2 + D\<^sup>2 = ((Re E)\<^sup>2 + (Im E)\<^sup>2) * ((Re E')\<^sup>2 + (Im E')\<^sup>2)" unfolding t_def D_def by algebra
  hence "t = 1 \<or> t = - 1" unfolding n D by (simp add: power2_eq_1_iff)
  moreover have "Re E' * ((Re E)\<^sup>2 + (Im E)\<^sup>2) = t * Re E - D * Im E" "Im E' * ((Re E)\<^sup>2 + (Im E)\<^sup>2) = t * Im E + D * Re E"
    unfolding t_def D_def by algebra+
  ultimately show ?thesis unfolding n D by (auto simp: complex_eq_iff)
qed

text \<open>The products of the columns for two planes with the same pairs and the same sign.\<close>

lemma same_kind_products:
  fixes w :: "4 \<Rightarrow> complex ^ 'd::finite"
  assumes X: "\<And>x y. cinner x y = 3 / 4 * (\<Sum>a\<in>UNIV. cinner x (w a) * cinner (w a) y)" and h: "h * cnj h = 1"
    and 1: "far_shape w h D x y b c d \<theta> E G" and 2: "far_shape w h D x' y' b c d \<theta> (of_real \<alpha> * E) (of_real \<beta> * G)"
  shows "cinner x x' = of_real ((\<alpha> + \<beta>) / 2)" and "cinner x y' = of_real ((\<alpha> - \<beta>) / 2) * (q3 * of_real \<theta> * cnj h)"
    and "cinner y x' = of_real ((\<alpha> - \<beta>) / 2) * (q3 * of_real \<theta> * h)" and "cinner y y' = of_real (2 / 3 + (\<alpha> + \<beta>) / 6)"
proof -
  note S1 = 1[unfolded far_shape_def] and S2 = 2[unfolded far_shape_def]
  have P: "pairing b c d" using S1 by blast
  have E: "E * cnj E = 1" and G: "G * cnj G = 1" and t: "complex_of_real \<theta> * of_real \<theta> = 1"
    using S1 by (blast, blast, metis of_real_1 of_real_mult)
  note C = S1[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
    S2[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  have vx: "cinner (w 1) x = q3 * h\<^sup>2 * E" "cinner (w b) x = - (q3 * h\<^sup>2 * E)" "cinner (w c) x = q3 * h\<^sup>2 * G" "cinner (w d) x = - (q3 * h\<^sup>2 * G)"
    and vy: "cinner (w 1) y = (1 + of_real \<theta> * h * (1 + E)) / 3" "cinner (w b) y = (1 + of_real \<theta> * h * (1 - E)) / 3"
      "cinner (w c) y = (1 - of_real \<theta> * h * (1 + G)) / 3" "cinner (w d) y = (1 - of_real \<theta> * h * (1 - G)) / 3"
    and vx': "cinner (w 1) x' = q3 * h\<^sup>2 * (of_real \<alpha> * E)" "cinner (w b) x' = - (q3 * h\<^sup>2 * (of_real \<alpha> * E))" "cinner (w c) x' = q3 * h\<^sup>2 * (of_real \<beta> * G)" "cinner (w d) x' = - (q3 * h\<^sup>2 * (of_real \<beta> * G))"
    and vy': "cinner (w 1) y' = (1 + of_real \<theta> * h * (1 + of_real \<alpha> * E)) / 3" "cinner (w b) y' = (1 + of_real \<theta> * h * (1 - of_real \<alpha> * E)) / 3"
      "cinner (w c) y' = (1 - of_real \<theta> * h * (1 + of_real \<beta> * G)) / 3" "cinner (w d) y' = (1 - of_real \<theta> * h * (1 - of_real \<beta> * G)) / 3"
    using C by blast+
  note Y = four_planes_products[OF X P]
  define H T where "H = cnj h" and "T = complex_of_real \<theta>"
  have hH: "h * H = 1" and tT: "T * T = 1" and cH: "cnj H = h" and cT: "cnj T = T" using h t by (simp_all add: H_def T_def)
  note cn = complex_cnj_mult complex_cnj_add complex_cnj_diff complex_cnj_minus complex_cnj_divide complex_cnj_one complex_cnj_power complex_cnj_numeral
    q3(2) H_def[symmetric] T_def[symmetric] cH cT complex_cnj_complex_of_real
  have "cinner x x' = 3 / 2 * (q3 * q3) * (h * H)\<^sup>2 * (of_real \<alpha> * (E * cnj E) + of_real \<beta> * (G * cnj G))"
    unfolding Y[of x x'] vx vx' cn by algebra
  thus "cinner x x' = of_real ((\<alpha> + \<beta>) / 2)" unfolding hH q3(1) E G by simp
  have "cinner x y' = q3 * T * H * (h * H) * (of_real \<alpha> * (E * cnj E) - of_real \<beta> * (G * cnj G)) / 2"
    unfolding Y[of x y'] vx vy' cn by (simp add: algebra_simps power2_eq_square add_divide_distrib diff_divide_distrib)
  thus "cinner x y' = of_real ((\<alpha> - \<beta>) / 2) * (q3 * of_real \<theta> * cnj h)" unfolding E G H_def T_def h by simp
  have "cinner y x' = q3 * T * h * (h * H) * (of_real \<alpha> * (E * cnj E) - of_real \<beta> * (G * cnj G)) / 2"
    unfolding Y[of y x'] vy vx' cn by (simp add: algebra_simps power2_eq_square add_divide_distrib diff_divide_distrib)
  thus "cinner y x' = of_real ((\<alpha> - \<beta>) / 2) * (q3 * of_real \<theta> * h)" unfolding E G H_def T_def h by simp
  have "cinner y y' = 1 / 3 + (T * T) * (h * H) * (4 + 2 * of_real \<alpha> * (E * cnj E) + 2 * of_real \<beta> * (G * cnj G)) / 12"
    unfolding Y[of y y'] vy vy' cn by (simp add: algebra_simps add_divide_distrib diff_divide_distrib)
  thus "cinner y y' = of_real (2 / 3 + (\<alpha> + \<beta>) / 6)" unfolding hH tT E G by (simp add: add_divide_distrib)
qed

text \<open>The products for two planes with different pairs.\<close>

lemma different_kinds:
  fixes w :: "4 \<Rightarrow> complex ^ 'd::finite"
  assumes X: "\<And>x y. cinner x y = 3 / 4 * (\<Sum>a\<in>UNIV. cinner x (w a) * cinner (w a) y)" and h: "h * cnj h = 1"
    and 1: "far_shape w h D x y b c d \<theta> E G" and 2: "far_shape w h D x' y' c d b \<theta>' E' G'"
    and n: "cmod (cinner x y') = cmod (cinner y x')"
  shows "Im (G * cnj E) * Im (E' - G') + Im (G' * cnj E') * Im (E + G) = 0"
proof -
  note S1 = 1[unfolded far_shape_def] and S2 = 2[unfolded far_shape_def]
  have P: "pairing b c d" using S1 by blast
  have E: "E * cnj E = 1" and G: "G * cnj G = 1" and t: "complex_of_real \<theta> * of_real \<theta> = 1"
    using S1 by (blast, blast, metis of_real_1 of_real_mult)
  have E': "E' * cnj E' = 1" and G': "G' * cnj G' = 1" and t': "complex_of_real \<theta>' * of_real \<theta>' = 1"
    using S2 by (blast, blast, metis of_real_1 of_real_mult)
  have vx: "cinner (w 1) x = q3 * h\<^sup>2 * E" "cinner (w b) x = - (q3 * h\<^sup>2 * E)" "cinner (w c) x = q3 * h\<^sup>2 * G" "cinner (w d) x = - (q3 * h\<^sup>2 * G)"
    and vy: "cinner (w 1) y = (1 + of_real \<theta> * h * (1 + E)) / 3" "cinner (w b) y = (1 + of_real \<theta> * h * (1 - E)) / 3"
      "cinner (w c) y = (1 - of_real \<theta> * h * (1 + G)) / 3" "cinner (w d) y = (1 - of_real \<theta> * h * (1 - G)) / 3"
    using S1 by blast+
  have vx': "cinner (w 1) x' = q3 * h\<^sup>2 * E'" "cinner (w c) x' = - (q3 * h\<^sup>2 * E')" "cinner (w d) x' = q3 * h\<^sup>2 * G'" "cinner (w b) x' = - (q3 * h\<^sup>2 * G')"
    and vy': "cinner (w 1) y' = (1 + of_real \<theta>' * h * (1 + E')) / 3" "cinner (w c) y' = (1 + of_real \<theta>' * h * (1 - E')) / 3"
      "cinner (w d) y' = (1 - of_real \<theta>' * h * (1 + G')) / 3" "cinner (w b) y' = (1 - of_real \<theta>' * h * (1 - G')) / 3"
    using S2 by blast+
  note Y = four_planes_products[OF X P]
  define N1 where "N1 = 2 * (cnj E + cnj G) + (cnj E - cnj G) * (E' - G')"
  define N2 where "N2 = 2 * (E' - G') + (E' + G') * (cnj E + cnj G)"
  have "cinner x y' = q3 * cnj h * of_real \<theta>' * (h * cnj h) * N1 / 4"
    unfolding Y[of x y'] vx vy' N1_def complex_cnj_mult complex_cnj_minus complex_cnj_power q3(2) by (simp add: algebra_simps power2_eq_square add_divide_distrib diff_divide_distrib)
  hence a: "cinner x y' = q3 * cnj h * of_real \<theta>' * N1 / 4" unfolding h by simp
  have "cinner y x' = q3 * h * of_real \<theta> * (h * cnj h) * N2 / 4"
    unfolding Y[of y x'] vy vx' N2_def complex_cnj_mult complex_cnj_add complex_cnj_diff complex_cnj_divide complex_cnj_one complex_cnj_numeral complex_cnj_complex_of_real
    by (simp add: algebra_simps power2_eq_square add_divide_distrib diff_divide_distrib)
  hence b: "cinner y x' = q3 * h * of_real \<theta> * N2 / 4" unfolding h by simp
  have un: "cmod z = 1" if "z * cnj z = 1" for z
  proof -
    have "(cmod z)\<^sup>2 = 1" using that unfolding complex_norm_square[symmetric] by (metis of_real_eq_1_iff)
    thus ?thesis by (simp add: power2_eq_1_iff) (metis abs_norm_cancel abs_1 abs_minus_cancel)
  qed
  have "cmod h = 1" "cmod (cnj h) = 1" "cmod (complex_of_real \<theta>) = 1" "cmod (complex_of_real \<theta>') = 1"
    using un[OF h] un[of "of_real \<theta>", unfolded complex_cnj_complex_of_real, OF t] un[of "of_real \<theta>'", unfolded complex_cnj_complex_of_real, OF t']
    by (simp_all only: complex_mod_cnj)
  hence "cmod q3 * cmod N1 = cmod q3 * cmod N2" using n unfolding a b norm_mult norm_divide by simp
  hence "cmod N1 = cmod N2" using q3(3) by simp
  hence N: "N1 * cnj N1 = N2 * cnj N2" unfolding complex_norm_square[symmetric] by simp
  let ?g = "G * cnj E - E * cnj G" and ?g' = "G' * cnj E' - E' * cnj G'"
  have "N1 * cnj N1 - N2 * cnj N2 = 2 * (?g * ((E' - G') - cnj (E' - G')) + ?g' * ((E + G) - cnj (E + G)))
     - 2 * (E' * cnj G' - E' + G' * cnj E' + G' - cnj E' + cnj G' - 2) * (E * cnj E - 1)
     - 2 * (E' * cnj G' + E' + G' * cnj E' - G' + cnj E' - cnj G' - 2) * (G * cnj G - 1)
     - 2 * (E * cnj G + E + G * cnj E + G + cnj E + cnj G + 2) * (E' * cnj E' - 1)
     - 2 * (E * cnj G - E + G * cnj E - G - cnj E - cnj G + 2) * (G' * cnj G' - 1)"
    unfolding N1_def N2_def complex_cnj_add complex_cnj_diff complex_cnj_mult complex_cnj_cnj complex_cnj_numeral by algebra
  hence "2 * (?g * ((E' - G') - cnj (E' - G')) + ?g' * ((E + G) - cnj (E + G))) = 0"
    unfolding N E G E' G' by (simp only: diff_self mult_zero_right diff_zero)
  hence "?g * ((E' - G') - cnj (E' - G')) + ?g' * ((E + G) - cnj (E + G)) = 0"
    unfolding mult_eq_0_iff by simp
  moreover have "z - cnj z = 2 * \<i> * of_real (Im z)" for z by (simp add: complex_eq_iff)
  moreover have "?g = 2 * \<i> * of_real (Im (G * cnj E))" "?g' = 2 * \<i> * of_real (Im (G' * cnj E'))" by (simp_all add: complex_eq_iff)
  moreover have "2 * \<i> * x * (2 * \<i> * y) + 2 * \<i> * z * (2 * \<i> * w) = - 4 * (x * y + z * w)" for x y z w :: complex
    by (simp add: algebra_simps)
  ultimately have "- 4 * complex_of_real (Im (G * cnj E) * Im (E' - G') + Im (G' * cnj E') * Im (E + G)) = 0"
    by (simp only: of_real_add of_real_mult)
  hence "complex_of_real (Im (G * cnj E) * Im (E' - G') + Im (G' * cnj E') * Im (E + G)) = 0" unfolding mult_eq_0_iff by simp
  thus ?thesis unfolding of_real_eq_0_iff .
qed

lemma far_shape_independent:
  assumes s: "far_shape w h (line_vector \<mu> \<rho> \<rho>') x y b c d \<theta> E G" and r: "\<rho> + \<rho>' \<noteq> 0" and U: "1 - \<mu>\<^sup>2 - \<rho> * \<rho>' \<noteq> 0"
  shows "Im (G * cnj E) \<noteq> 0"
proof
  assume z: "Im (G * cnj E) = 0"
  let ?D = "line_vector \<mu> \<rho> \<rho>'"
  have h: "E * cnj E = 1" "G * cnj G = 1" "Re (cnj E * ?D \<theta>) = 0" "Re (cnj G * ?D (- \<theta>)) = 0" "\<theta> * \<theta> = 1"
    using s unfolding far_shape_def by blast+
  have "Re (cnj E * (\<i> * E)) = 0" "Re (cnj G * (\<i> * E)) = 0" "\<i> * E \<noteq> 0" using z h(1) by (auto simp: algebra_simps)
  hence "G = E \<or> G = - E" by (rule unit_real_multiple[OF h(1,2)])
  hence g: "Re (cnj E * ?D (- \<theta>)) = 0" using h(4) by auto
  let ?U = "1 - \<mu>\<^sup>2 - \<rho> * \<rho>'"
  have a: "Re E * ?U + Im E * (\<mu> * (\<rho>' - \<rho>) + \<theta> * (\<rho> + \<rho>')) = 0" "Re E * ?U + Im E * (\<mu> * (\<rho>' - \<rho>) + - \<theta> * (\<rho> + \<rho>')) = 0"
    using h(3) g unfolding line_vector_def by simp_all
  have "Im E * (\<theta> * (\<rho> + \<rho>')) = 0" using a by algebra
  hence "Im E = 0" using r h(5) by auto
  hence "Re E = 0" using a(1) U by simp
  thus False using \<open>Im E = 0\<close> h(1) by (simp add: complex_eq_iff)
qed

lemma far_shape_exists:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes F: "four_planes V v u pl \<sigma>" and D: "plane_data V e s n" and T: "vector_condition \<tau> \<xi> \<eta> s n" and d: "CARD('d) = 4"
    and iso: "\<And>k a b. cinner (col (V k) a) (col (V k) b) = (if a = b then 1 else 0)" and k: "k \<notin> range pl"
    and h: "cmod h = 1" and p: "0 < second_weight \<xi>" "0 < second_weight \<eta>" and r: "\<rho> + \<rho>' \<noteq> 0"
    and X: "offdiag \<xi> = of_real (second_weight \<xi>) * h * Complex \<mu> \<rho>" and Y: "offdiag \<eta> = of_real (second_weight \<eta>) * h * Complex (- \<mu>) \<rho>'"
  shows "\<exists>\<zeta> b c d \<theta> E G. cmod \<zeta> = 1 \<and> far_shape (\<lambda>a. u a + q3 *s v) h (line_vector \<mu> \<rho> \<rho>') (\<zeta> *s col (V k) 1) (\<zeta> *s col (V k) 2) b c d \<theta> E G"
proof -
  obtain \<zeta> \<epsilon> r where z: "cmod \<zeta> = 1" and va: "cinner v (\<zeta> *s col (V k) 1) = 0" and vb: "cinner v (\<zeta> *s col (V k) 2) = q3"
    and R: "\<And>a. cmod (\<epsilon> a) = 1 \<and> cinner (u a) (\<zeta> *s col (V k) 1) = q3 * (\<epsilon> a)\<^sup>2 \<and>
          cinner (u a) (\<zeta> *s col (V k) 2) = 2 / 3 * (of_real (r a) * \<epsilon> a) \<and>
          (dot (\<epsilon> a) (offdiag \<xi>) + r a * second_weight \<xi>) * (dot (\<epsilon> a) (offdiag \<eta>) + r a * second_weight \<eta>) = \<tau>"
    using far_plane_data[OF F D T k] by blast
  have e1: "cmod (\<epsilon> a) = 1" and ua: "cinner (u a) (\<zeta> *s col (V k) 1) = q3 * (\<epsilon> a)\<^sup>2"
    and ub: "cinner (u a) (\<zeta> *s col (V k) 2) = 2 / 3 * (of_real (r a) * \<epsilon> a)"
    and Tk: "(dot (\<epsilon> a) (offdiag \<xi>) + r a * second_weight \<xi>) * (dot (\<epsilon> a) (offdiag \<eta>) + r a * second_weight \<eta>) = \<tau>" for a
    using R[of a] by blast+
  have zz: "cnj \<zeta> * \<zeta> = 1" using z by (simp only: mult.commute[of "cnj \<zeta>"] complex_norm_square[symmetric]) simp
  have bb: "cinner (\<zeta> *s col (V k) 2) (\<zeta> *s col (V k) 2) = 1"
    unfolding cinner_scale_left cinner_scale_right iso using zz by (simp add: mult.commute[of \<zeta>] mult.assoc[symmetric])
  note S = far_plane_sums[OF F d bb va vb ua ub e1]
  obtain h' b c d where P: "pairing b c d" and h'1: "cmod h' = 1" and eb: "(\<epsilon> b)\<^sup>2 = - (\<epsilon> 1)\<^sup>2" and ed: "(\<epsilon> d)\<^sup>2 = - (\<epsilon> c)\<^sup>2"
    and k1: "\<forall>a\<in>{1, b}. of_real (r a) * \<epsilon> a = (h' + cnj h' * (\<epsilon> a)\<^sup>2) / 2" and k2: "\<forall>a\<in>{c, d}. of_real (r a) * \<epsilon> a = - (h' + cnj h' * (\<epsilon> a)\<^sup>2) / 2"
    and ort: "second_weight \<eta> * dot h' (offdiag \<xi>) + second_weight \<xi> * dot h' (offdiag \<eta>) = 0"
    and q1: "Re (cnj ((\<epsilon> 1)\<^sup>2) * ((offdiag \<xi> + of_real (second_weight \<xi>) * h') * (offdiag \<eta> + of_real (second_weight \<eta>) * h'))) = 0"
    and q2: "Re (cnj ((\<epsilon> c)\<^sup>2) * ((offdiag \<xi> - of_real (second_weight \<xi>) * h') * (offdiag \<eta> - of_real (second_weight \<eta>) * h'))) = 0"
    using far_plane_pairing[OF e1 S Tk] by blast
  let ?p = "second_weight \<xi>" and ?p' = "second_weight \<eta>"
  have hh: "h * cnj h = 1" using h by (simp only: complex_norm_square[symmetric]) simp
  have hh': "h' * cnj h' = 1" using h'1 by (simp only: complex_norm_square[symmetric]) simp
  have "?p' * dot h' (offdiag \<xi>) + ?p * dot h' (offdiag \<eta>) = ?p * ?p' * (\<rho> + \<rho>') * Re (cnj h' * (\<i> * h))"
    unfolding X Y dot_def by (simp add: algebra_simps)
  hence "Re (cnj h' * (\<i> * h)) = 0" using ort p r by simp
  moreover have "Re (cnj h * (\<i> * h)) = 0" by (simp add: algebra_simps)
  moreover have "\<i> * h \<noteq> 0" using h by auto
  ultimately have "h' = h \<or> h' = - h" using unit_real_multiple[OF hh hh'] by blast
  then obtain \<theta> :: real where h': "h' = of_real \<theta> * h" and t: "\<theta> * \<theta> = 1" by (metis mult_1_left mult_minus_left mult_minus_right minus_minus of_real_1 of_real_minus)
  have tc: "complex_of_real \<theta> * of_real \<theta> = 1" using t by (metis of_real_1 of_real_mult)
  define E where "E = (\<epsilon> 1)\<^sup>2 * (cnj h)\<^sup>2"
  define G where "G = (\<epsilon> c)\<^sup>2 * (cnj h)\<^sup>2"
  have hsq: "h\<^sup>2 * (cnj h)\<^sup>2 = 1" using hh by (metis power_mult_distrib power_one)
  have eE: "(\<epsilon> 1)\<^sup>2 = h\<^sup>2 * E" and eG: "(\<epsilon> c)\<^sup>2 = h\<^sup>2 * G"
    unfolding E_def G_def using hsq by (simp_all add: mult.left_commute)
  have nn: "z\<^sup>2 * (cnj h)\<^sup>2 * cnj (z\<^sup>2 * (cnj h)\<^sup>2) = 1" if "cmod z = 1" for z
    unfolding complex_norm_square[symmetric] norm_mult norm_power that using h by simp
  have line: "(offdiag \<xi> + of_real ?p * (of_real x * h)) * (offdiag \<eta> + of_real ?p' * (of_real x * h)) = of_real (?p * ?p') * (h\<^sup>2 * line_vector \<mu> \<rho> \<rho>' x)"
    if "x * x = 1" for x
  proof -
    have "line_vector \<mu> \<rho> \<rho>' x = (Complex \<mu> \<rho> + of_real x) * (Complex (- \<mu>) \<rho>' + of_real x)"
      unfolding line_vector_def complex_eq_iff using that by (simp add: algebra_simps power2_eq_square)
    thus ?thesis unfolding X Y of_real_mult by algebra
  qed
  have l1: "Re (cnj E * line_vector \<mu> \<rho> \<rho>' \<theta>) = 0"
  proof -
    have "cnj ((\<epsilon> 1)\<^sup>2) * (of_real (?p * ?p') * (h\<^sup>2 * line_vector \<mu> \<rho> \<rho>' \<theta>)) = of_real (?p * ?p') * (cnj E * line_vector \<mu> \<rho> \<rho>' \<theta>)"
      unfolding E_def complex_cnj_mult complex_cnj_power complex_cnj_cnj by algebra
    note eq = this
    have "Re (of_real (?p * ?p') * (cnj E * line_vector \<mu> \<rho> \<rho>' \<theta>)) = 0" using q1 unfolding h' line[OF t] eq .
    thus ?thesis unfolding Re_complex_of_real times_complex.simps Im_complex_of_real using p by simp
  qed
  have l2: "Re (cnj G * line_vector \<mu> \<rho> \<rho>' (- \<theta>)) = 0"
  proof -
    have m: "a - of_real q * (of_real \<theta> * h) = a + of_real q * (of_real (- \<theta>) * h)" for a q by simp
    have t': "(- \<theta>) * (- \<theta>) = 1" using t by simp
    have "cnj ((\<epsilon> c)\<^sup>2) * (of_real (?p * ?p') * (h\<^sup>2 * line_vector \<mu> \<rho> \<rho>' (- \<theta>))) = of_real (?p * ?p') * (cnj G * line_vector \<mu> \<rho> \<rho>' (- \<theta>))"
      unfolding G_def complex_cnj_mult complex_cnj_power complex_cnj_cnj by algebra
    note eq = this
    have "Re (of_real (?p * ?p') * (cnj G * line_vector \<mu> \<rho> \<rho>' (- \<theta>))) = 0" using q2 unfolding h' m line[OF t'] eq .
    thus ?thesis unfolding Re_complex_of_real times_complex.simps Im_complex_of_real using p by simp
  qed
  have wx: "cinner (u a + q3 *s v) (\<zeta> *s col (V k) 1) = q3 * (\<epsilon> a)\<^sup>2" for a
    unfolding cinner_add_left cinner_scale_left[of q3] ua va by simp
  have wy: "cinner (u a + q3 *s v) (\<zeta> *s col (V k) 2) = 2 / 3 * (of_real (r a) * \<epsilon> a) + 1 / 3" for a
    unfolding cinner_add_left cinner_scale_left[of q3] ub vb q3(2) q3(1) ..
  have hE: "h' + cnj h' * (h\<^sup>2 * w) = of_real \<theta> * h * (1 + w)" for w
  proof -
    have "h' + cnj h' * (h\<^sup>2 * w) = of_real \<theta> * h * (1 + (h * cnj h) * w)"
      unfolding h' complex_cnj_mult complex_cnj_complex_of_real by algebra
    thus ?thesis unfolding hh by simp
  qed
  have y1: "of_real (r 1) * \<epsilon> 1 = of_real \<theta> * h * (1 + E) / 2" and y2: "of_real (r b) * \<epsilon> b = of_real \<theta> * h * (1 - E) / 2"
    and y3: "of_real (r c) * \<epsilon> c = - (of_real \<theta> * h * (1 + G)) / 2" and y4: "of_real (r d) * \<epsilon> d = - (of_real \<theta> * h * (1 - G)) / 2"
  proof -
    have m: "cnj h' * (- (h\<^sup>2 * w)) = cnj h' * (h\<^sup>2 * (- w))" for w by simp
    show "of_real (r 1) * \<epsilon> 1 = of_real \<theta> * h * (1 + E) / 2" "of_real (r b) * \<epsilon> b = of_real \<theta> * h * (1 - E) / 2"
      using k1 unfolding ball_simps eb eE m hE by simp_all
    show "of_real (r c) * \<epsilon> c = - (of_real \<theta> * h * (1 + G)) / 2" "of_real (r d) * \<epsilon> d = - (of_real \<theta> * h * (1 - G)) / 2"
      using k2 unfolding ball_simps ed eG m hE by simp_all
  qed
  have fin: "2 / 3 * (z / 2) + 1 / 3 = (1 + z) / 3" "2 / 3 * (- z / 2) + 1 / 3 = (1 - z) / 3" for z :: complex by (simp_all add: field_simps)
  have "far_shape (\<lambda>a. u a + q3 *s v) h (line_vector \<mu> \<rho> \<rho>') (\<zeta> *s col (V k) 1) (\<zeta> *s col (V k) 2) b c d \<theta> E G"
    unfolding far_shape_def wx wy y1 y2 y3 y4 eb ed eE eG fin
    using P t l1 l2 nn[OF e1[of 1]] nn[OF e1[of c]] by (simp add: E_def[symmetric] G_def[symmetric] mult.assoc)
  thus ?thesis using z by blast
qed

lemma phased_products:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes D: "plane_data V e s n" and jk: "j \<noteq> k" and z: "cmod \<zeta> = 1" "cmod \<zeta>' = 1"
  shows "\<exists>\<delta>. cmod \<delta> = 1 \<and> (\<forall>a b. cinner (\<zeta> *s col (V j) a) (\<zeta>' *s col (V k) b) = \<delta> * pauli_mat (s j k) (n j k) $ a $ b)"
proof (intro exI[of _ "cnj \<zeta> * \<zeta>' * e j k"] conjI allI)
  show "cmod (cnj \<zeta> * \<zeta>' * e j k) = 1" unfolding norm_mult complex_mod_cnj z plane_dataD(1)[OF D jk] by simp
  show "cinner (\<zeta> *s col (V j) a) (\<zeta>' *s col (V k) b) = cnj \<zeta> * \<zeta>' * e j k * pauli_mat (s j k) (n j k) $ a $ b" for a b
    unfolding cinner_scale_left cinner_scale_right cinner_col plane_dataD(6)[OF D jk] by (simp only: mult_ac)
qed

lemma far_plane_direction:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes F: "four_planes V v u pl \<sigma>" and D: "plane_data V e s n" and T: "vector_condition \<tau> \<xi> \<eta> s n" and d: "CARD('d) = 4"
    and iso: "\<And>k a b. cinner (col (V k) a) (col (V k) b) = (if a = b then 1 else 0)" and k: "k \<notin> range pl"
  shows "\<exists>h. cmod h = 1 \<and> dot (offdiag \<xi>) (offdiag \<eta>) + second_weight \<xi> * second_weight \<eta> = 2 * \<tau> \<and>
     second_weight \<eta> * dot h (offdiag \<xi>) + second_weight \<xi> * dot h (offdiag \<eta>) = 0"
proof -
  obtain \<zeta> \<epsilon> r where z: "cmod \<zeta> = 1" and va: "cinner v (\<zeta> *s col (V k) 1) = 0" and vb: "cinner v (\<zeta> *s col (V k) 2) = q3"
    and R: "\<And>a. cmod (\<epsilon> a) = 1 \<and> cinner (u a) (\<zeta> *s col (V k) 1) = q3 * (\<epsilon> a)\<^sup>2 \<and>
          cinner (u a) (\<zeta> *s col (V k) 2) = 2 / 3 * (of_real (r a) * \<epsilon> a) \<and>
          (dot (\<epsilon> a) (offdiag \<xi>) + r a * second_weight \<xi>) * (dot (\<epsilon> a) (offdiag \<eta>) + r a * second_weight \<eta>) = \<tau>"
    using far_plane_data[OF F D T k] by blast
  have e1: "cmod (\<epsilon> a) = 1" and ua: "cinner (u a) (\<zeta> *s col (V k) 1) = q3 * (\<epsilon> a)\<^sup>2"
    and ub: "cinner (u a) (\<zeta> *s col (V k) 2) = 2 / 3 * (of_real (r a) * \<epsilon> a)"
    and Tk: "(dot (\<epsilon> a) (offdiag \<xi>) + r a * second_weight \<xi>) * (dot (\<epsilon> a) (offdiag \<eta>) + r a * second_weight \<eta>) = \<tau>" for a
    using R[of a] by blast+
  have zz: "cnj \<zeta> * \<zeta> = 1" using z by (simp only: mult.commute[of "cnj \<zeta>"] complex_norm_square[symmetric]) simp
  have bb: "cinner (\<zeta> *s col (V k) 2) (\<zeta> *s col (V k) 2) = 1"
    unfolding cinner_scale_left cinner_scale_right iso using zz by (simp add: mult.commute[of \<zeta>] mult.assoc[symmetric])
  show ?thesis using far_plane_pairing[OF e1 far_plane_sums[OF F d bb va vb ua ub e1] Tk] by blast
qed

lemma weight_numbers:
  assumes "norm (\<xi> :: complex ^ 2) = 1"
  shows "(cmod (offdiag \<xi>))\<^sup>2 = 2 * second_weight \<xi> - 3 * (second_weight \<xi>)\<^sup>2" and "0 \<le> second_weight \<xi>"
    and "quad_form (pauli_mat 1 (vector [0, 0, 2 / 3])) \<xi> = of_real (1 - 2 * second_weight \<xi>)"
proof -
  have "(norm \<xi>)\<^sup>2 = (cmod (\<xi> $ 1))\<^sup>2 + (cmod (\<xi> $ 2))\<^sup>2" unfolding norm_vec_def L2_set_def by (simp add: sum_2)
  hence a: "(cmod (\<xi> $ 1))\<^sup>2 = 1 - (cmod (\<xi> $ 2))\<^sup>2" using assms by simp
  have q: "(cmod q3)\<^sup>2 = 1 / 3"
  proof -
    have "complex_of_real ((cmod q3)\<^sup>2) = of_real (1 / 3)" unfolding complex_norm_square q3(2) q3(1) by simp
    thus ?thesis unfolding of_real_eq_iff .
  qed
  have "(cmod (offdiag \<xi>))\<^sup>2 = 4 / 3 * (cmod (\<xi> $ 1))\<^sup>2 * (cmod (\<xi> $ 2))\<^sup>2"
    unfolding offdiag_def norm_mult power_mult_distrib complex_mod_cnj q by simp
  thus "(cmod (offdiag \<xi>))\<^sup>2 = 2 * second_weight \<xi> - 3 * (second_weight \<xi>)\<^sup>2"
    unfolding a second_weight_def by (simp add: field_simps power2_eq_square)
  show "0 \<le> second_weight \<xi>" unfolding second_weight_def by simp
  show "quad_form (pauli_mat 1 (vector [0, 0, 2 / 3])) \<xi> = of_real (1 - 2 * second_weight \<xi>)"
    by (subst quad_form_entries[of _ 1 0 "- 1 / 3"]) (simp_all add: pauli_mat_entries a second_weight_def complex_eq_iff)
qed

lemma fibres_of_two:
  assumes A: "finite A" "card A = 2 * card B" and B: "finite B" "f ` A \<subseteq> B" and le: "\<And>y. y \<in> B \<Longrightarrow> card {x \<in> A. f x = y} \<le> 2" and y: "y \<in> B"
  shows "card {x \<in> A. f x = y} = 2"
proof (rule ccontr)
  assume "card {x \<in> A. f x = y} \<noteq> 2"
  hence "card {x \<in> A. f x = y} < 2" using le[OF y] by simp
  hence "(\<Sum>y\<in>B. card {x \<in> A. f x = y}) < (\<Sum>y\<in>B. 2)" by (intro sum_strict_mono_ex1) (use B y le in auto)
  moreover have "(\<Sum>y\<in>B. card {x \<in> A. f x = y}) = card A" using sum_fun_comp[OF A(1) B, of "\<lambda>_. 1::nat"] by simp
  ultimately show False using A(2) by simp
qed

theorem planes_do_not_meet_normal_form:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes M: "meeting_planes V e s n i j" and T: "vector_condition \<tau> \<xi> \<eta> s n" and t0: "\<tau> \<noteq> 0" and nx: "norm \<xi> = 1" and ny: "norm \<eta> = 1"
  shows False
proof -
  note M' = meeting_planesD[OF M] and P = meeting_products[OF M]
  obtain v u pl \<sigma> where F: "four_planes V v u pl \<sigma>" using four_planes_exist[OF M T t0] by blast
  define A where "A = UNIV - range pl"
  have "inj pl" using F unfolding four_planes_def by blast
  hence cA: "card A = 12" unfolding A_def using M'(4) by (simp add: card_Diff_subset card_image)
  then obtain k0 where "k0 \<in> A" by fastforce
  hence k0: "k0 \<notin> range pl" unfolding A_def by blast
  let ?p = "second_weight \<xi>" and ?p' = "second_weight \<eta>"
  obtain h where h: "cmod h = 1" and XY: "dot (offdiag \<xi>) (offdiag \<eta>) + ?p * ?p' = 2 * \<tau>" and hs: "?p' * dot h (offdiag \<xi>) + ?p * dot h (offdiag \<eta>) = 0"
    using far_plane_direction[OF F M'(2) T M'(3) P(1) k0] by blast
  have "complex_of_real ((1 - 2 * ?p) * (1 - 2 * ?p')) = of_real \<tau>"
    using T[unfolded vector_condition_def, rule_format, OF M'(5)] unfolding M'(6,7) weight_numbers(3)[OF nx] weight_numbers(3)[OF ny] of_real_mult .
  hence T12: "(1 - 2 * ?p) * (1 - 2 * ?p') = \<tau>" unfolding of_real_eq_iff .
  obtain \<mu> \<rho> \<rho>' where p: "0 < ?p" "0 < ?p'" and X: "offdiag \<xi> = of_real ?p * h * Complex \<mu> \<rho>" and Y: "offdiag \<eta> = of_real ?p' * h * Complex (- \<mu>) \<rho>'"
    and r: "\<rho> + \<rho>' \<noteq> 0" and U: "1 - \<mu>\<^sup>2 - \<rho> * \<rho>' \<noteq> 0" and nt: "?p * ?p' * (1 - \<mu>\<^sup>2) \<noteq> \<tau>"
    using claim_numbers[OF h t0 weight_numbers(1)[OF nx] weight_numbers(1)[OF ny] weight_numbers(2)[OF nx] weight_numbers(2)[OF ny] T12 XY hs] by blast
  define w where "w = (\<lambda>a. u a + q3 *s v)"
  define Dl where "Dl = line_vector \<mu> \<rho> \<rho>'"
  have hh: "h * cnj h = 1" using h by (simp only: complex_norm_square[symmetric]) simp
  have E: "\<And>x y. cinner x y = 3 / 4 * (\<Sum>a\<in>UNIV. cinner x (w a) * cinner (w a) y)" unfolding w_def by (rule four_planes_expansion[OF F M'(3)])
  have "\<forall>k. \<exists>\<zeta> b c d \<theta> E G. k \<in> A \<longrightarrow> cmod \<zeta> = 1 \<and> far_shape w h Dl (\<zeta> *s col (V k) 1) (\<zeta> *s col (V k) 2) b c d \<theta> E G"
    unfolding w_def Dl_def A_def using far_shape_exists[OF F M'(2) T M'(3) P(1) _ h p r X Y] by blast
  then obtain z b c d \<theta> E1 G1 where S: "\<And>k. k \<in> A \<Longrightarrow> cmod (z k) = 1 \<and> far_shape w h Dl (z k *s col (V k) 1) (z k *s col (V k) 2) (b k) (c k) (d k) (\<theta> k) (E1 k) (G1 k)"
    by metis
  have z1: "cmod (z k) = 1" and sh: "far_shape w h Dl (z k *s col (V k) 1) (z k *s col (V k) 2) (b k) (c k) (d k) (\<theta> k) (E1 k) (G1 k)" if "k \<in> A" for k
    using S[OF that] by blast+
  have prodn: "cmod (cinner (z k *s col (V k) 1) (z l *s col (V l) 2)) = cmod (cinner (z k *s col (V k) 2) (z l *s col (V l) 1))"
    if kA: "k \<in> A" and lA: "l \<in> A" and kl: "k \<noteq> l" for k l
  proof -
    obtain \<delta> where Q: "\<And>a b. cinner (z k *s col (V k) a) (z l *s col (V l) b) = \<delta> * pauli_mat (s k l) (n k l) $ a $ b"
      using phased_products[OF M'(2) kl z1[OF kA] z1[OF lA]] by blast
    show ?thesis unfolding Q pauli_mat_entries norm_mult by (simp add: cmod_def)
  qed
  have cd: "c k = c l \<and> d k = d l" if k: "k \<in> A" and l: "l \<in> A" and b: "b k = b l" for k l
    using sh[OF k] sh[OF l] b unfolding far_shape_def pairing_def by auto
  have Dn: "Dl x \<noteq> 0" for x using U unfolding Dl_def line_vector_def by (simp add: complex_eq_iff)
  have opp: "E1 l = - E1 k \<and> G1 l = - G1 k" if kA: "k \<in> A" and lA: "l \<in> A" and kl: "k \<noteq> l" and bl: "b k = b l" and tl: "\<theta> k = \<theta> l" for k l
  proof -
    note sk = sh[OF kA] and sl = sh[OF lA, folded bl tl conjunct1[OF cd[OF kA lA bl]] conjunct2[OF cd[OF kA lA bl]]]
    have u: "E1 k * cnj (E1 k) = 1" "G1 k * cnj (G1 k) = 1" "Re (cnj (E1 k) * Dl (\<theta> k)) = 0" "Re (cnj (G1 k) * Dl (- \<theta> k)) = 0" and th: "\<theta> k * \<theta> k = 1"
      using sk unfolding far_shape_def by blast+
    have u': "E1 l * cnj (E1 l) = 1" "G1 l * cnj (G1 l) = 1" "Re (cnj (E1 l) * Dl (\<theta> k)) = 0" "Re (cnj (G1 l) * Dl (- \<theta> k)) = 0"
      using sl unfolding far_shape_def by blast+
    obtain \<alpha> :: real where al: "E1 l = of_real \<alpha> * E1 k" "\<alpha> = 1 \<or> \<alpha> = - 1"
      using unit_real_multiple[OF u(1) u'(1) u(3) u'(3) Dn] by (metis mult_1_left mult_minus_left of_real_1 of_real_minus)
    obtain \<beta> :: real where be: "G1 l = of_real \<beta> * G1 k" "\<beta> = 1 \<or> \<beta> = - 1"
      using unit_real_multiple[OF u(2) u'(2) u(4) u'(4) Dn] by (metis mult_1_left mult_minus_left of_real_1 of_real_minus)
    obtain \<delta> where dl: "cmod \<delta> = 1" and Q: "\<And>a b. cinner (z k *s col (V k) a) (z l *s col (V l) b) = \<delta> * pauli_mat (s k l) (n k l) $ a $ b"
      using phased_products[OF M'(2) kl z1[OF kA] z1[OF lA]] by blast
    note K = same_kind_products[OF E hh sk sl[unfolded al(1) be(1)], unfolded Q]
    have "\<not> (\<alpha> = 1 \<and> \<beta> = 1)"
    proof
      assume "\<alpha> = 1 \<and> \<beta> = 1"
      hence K': "\<delta> * pauli_mat (s k l) (n k l) $ 1 $ 1 = 1" "\<delta> * pauli_mat (s k l) (n k l) $ 1 $ 2 = 0" "\<delta> * pauli_mat (s k l) (n k l) $ 2 $ 2 = 1"
        using K by simp_all
      have "\<delta> \<noteq> 0" using dl by auto
      hence "pauli_mat (s k l) (n k l) $ 1 $ 2 = 0" using K'(2) by simp
      hence "n k l $ 1 = 0" "n k l $ 2 = 0" unfolding pauli_mat_entries by (simp_all add: complex_eq_iff)
      moreover have "pauli_mat (s k l) (n k l) $ 1 $ 1 = pauli_mat (s k l) (n k l) $ 2 $ 2" using K'(1,3) \<open>\<delta> \<noteq> 0\<close> by (metis mult_left_cancel)
      hence "n k l $ 3 = 0" unfolding pauli_mat_entries by (simp add: complex_eq_iff)
      ultimately have nz: "n k l \<bullet> n k l = 0" by (simp add: inner_vec_def sum_3)
      have "0 \<le> (s k l)\<^sup>2" by simp
      thus False using plane_dataD(5)[OF M'(2) kl] unfolding nz by linarith
    qed
    moreover have "\<not> \<beta> = - \<alpha>"
    proof
      assume bm: "\<beta> = - \<alpha>"
      let ?Z = "pauli_mat (s k l) (n k l)"
      have K': "\<delta> * ?Z $ 1 $ 1 = 0" "\<delta> * ?Z $ 1 $ 2 = of_real \<alpha> * (q3 * of_real (\<theta> k) * cnj h)" "\<delta> * ?Z $ 2 $ 1 = of_real \<alpha> * (q3 * of_real (\<theta> k) * h)"
        "\<delta> * ?Z $ 2 $ 2 = 2 / 3"
        using K unfolding bm by simp_all
      have "\<delta> * of_real (s k l) = 1"
      proof -
        have "\<delta> * (?Z $ 1 $ 1 + ?Z $ 2 $ 2) = 2 / 3" unfolding distrib_left K'(1,4) by simp
        moreover have "?Z $ 1 $ 1 + ?Z $ 2 $ 2 = 2 / 3 * of_real (s k l)" unfolding pauli_mat_entries by (simp add: complex_eq_iff)
        ultimately show ?thesis by simp
      qed
      hence "cmod \<delta> * \<bar>s k l\<bar> = 1" "\<delta> = inverse (of_real (s k l))" by (metis norm_mult norm_of_real norm_one, metis inverse_unique mult.commute)
      hence dd: "\<delta> * \<delta> = 1" using dl by (cases "0 \<le> s k l") auto
      have q: "\<delta> * quad_form ?Z x = of_real (second_weight x + \<alpha> * \<theta> k * dot h (offdiag x))" for x
      proof -
        have "\<delta> * quad_form ?Z x = cnj (x $ 1) * (\<delta> * ?Z $ 1 $ 1) * x $ 1 + cnj (x $ 1) * (\<delta> * ?Z $ 1 $ 2) * x $ 2
            + cnj (x $ 2) * (\<delta> * ?Z $ 2 $ 1) * x $ 1 + cnj (x $ 2) * (\<delta> * ?Z $ 2 $ 2) * x $ 2"
          unfolding quad_form_def sum_2 by (simp only: distrib_left mult_ac add_ac)
        also have "\<dots> = of_real (\<alpha> * \<theta> k) * ((cnj h * offdiag x + cnj (cnj h * offdiag x)) / 2) + 2 / 3 * (x $ 2 * cnj (x $ 2))"
          unfolding K' offdiag_def complex_cnj_mult q3(2) complex_cnj_cnj complex_cnj_numeral of_real_mult by algebra
        also have "\<dots> = of_real (second_weight x + \<alpha> * \<theta> k * dot h (offdiag x))"
          unfolding second_weight_def complex_norm_square[symmetric] dot_Re complex_add_cnj by simp
        finally show ?thesis .
      qed
      have dX: "dot h (offdiag \<xi>) = ?p * \<mu>" "dot h (offdiag \<eta>) = - (?p' * \<mu>)"
      proof -
        have g: "dot h (of_real x * h * w) = x * Re w" for x w
        proof -
          have "cnj h * (of_real x * h * w) = of_real x * (h * cnj h) * w" by (simp only: mult_ac)
          hence e: "cnj h * (of_real x * h * w) = of_real x * w" unfolding hh by simp
          show ?thesis unfolding dot_Re e by simp
        qed
        show "dot h (offdiag \<xi>) = ?p * \<mu>" "dot h (offdiag \<eta>) = - (?p' * \<mu>)" unfolding X Y g by simp_all
      qed
      have "(\<delta> * quad_form ?Z \<xi>) * (\<delta> * quad_form ?Z \<eta>) = (\<delta> * \<delta>) * (quad_form ?Z \<xi> * quad_form ?Z \<eta>)" by (simp only: mult_ac)
      also have "\<dots> = of_real \<tau>" unfolding dd using T[unfolded vector_condition_def, rule_format, OF kl] by simp
      finally have "(?p + \<alpha> * \<theta> k * (?p * \<mu>)) * (?p' + \<alpha> * \<theta> k * (- (?p' * \<mu>))) = \<tau>"
        unfolding q dX of_real_mult[symmetric] of_real_eq_iff .
      moreover have "(?p + \<alpha> * \<theta> k * (?p * \<mu>)) * (?p' + \<alpha> * \<theta> k * (- (?p' * \<mu>))) = ?p * ?p' * (1 - (\<alpha> * \<alpha>) * (\<theta> k * \<theta> k) * \<mu>\<^sup>2)" by algebra
      moreover have "\<alpha> * \<alpha> = 1" using al(2) by auto
      ultimately show False using nt th by simp
    qed
    ultimately show ?thesis using al be by auto
  qed
  define f where "f k = (b k, \<theta> k)" for k
  let ?B = "{2::4, 3, 4} \<times> {1::real, - 1}"
  have fB: "f ` A \<subseteq> ?B"
  proof
    fix y assume "y \<in> f ` A"
    then obtain k where k: "k \<in> A" "y = f k" by blast
    have "\<theta> k * \<theta> k = 1" "pairing (b k) (c k) (d k)" using sh[OF k(1)] unfolding far_shape_def by blast+
    thus "y \<in> ?B" unfolding k(2) f_def pairing_def by (auto simp: square_eq_1_iff)
  qed
  have E0: "E1 k \<noteq> 0" if "k \<in> A" for k using sh[OF that] unfolding far_shape_def by auto
  have two: "card {k \<in> A. f k = y} \<le> 2" for y
  proof (rule ccontr)
    assume "\<not> card {k \<in> A. f k = y} \<le> 2"
    hence "3 \<le> card {k \<in> A. f k = y}" by simp
    then obtain Q where Q: "Q \<subseteq> {k \<in> A. f k = y}" "card Q = 3" by (meson obtain_subset_with_card_n)
    then obtain k l m where klm: "Q = {k, l, m}" "k \<noteq> l" "k \<noteq> m" "l \<noteq> m" by (metis card_3_iff)
    hence kA: "k \<in> A" "l \<in> A" "m \<in> A" and "f k = y" "f l = y" "f m = y" using Q(1) by blast+
    hence bb: "b k = b l" "\<theta> k = \<theta> l" "b k = b m" "\<theta> k = \<theta> m" "b l = b m" "\<theta> l = \<theta> m" unfolding f_def by auto
    have "E1 l = - E1 k" "E1 m = - E1 k" "E1 m = - E1 l"
      using opp[OF kA(1,2) klm(2) bb(1,2)] opp[OF kA(1,3) klm(3) bb(3,4)] opp[OF kA(2,3) klm(4) bb(5,6)] by blast+
    thus False using E0[OF kA(1)] by simp
  qed
  have cB: "card A = 2 * card ?B" unfolding cA card_cartesian_product by simp
  have pairs: "\<exists>k l. k \<in> A \<and> l \<in> A \<and> b k = y \<and> b l = y \<and> E1 l = - E1 k \<and> G1 l = - G1 k" if "y \<in> {2, 3, 4}" for y
  proof -
    have "card {k \<in> A. f k = (y, 1)} = 2" by (rule fibres_of_two[OF _ cB _ fB two]) (use that in auto)
    then obtain k l where "{k \<in> A. f k = (y, 1)} = {k, l}" "k \<noteq> l" by (metis card_2_iff)
    hence kl: "k \<in> A" "l \<in> A" "k \<noteq> l" "f k = (y, 1)" "f l = (y, 1)" by blast+
    hence "b k = b l" "\<theta> k = \<theta> l" "b k = y" unfolding f_def by simp_all
    thus ?thesis using opp[OF kl(1-3)] kl(1,2) by metis
  qed
  have ind: "Im (G1 k * cnj (E1 k)) \<noteq> 0" if "k \<in> A" for k using far_shape_independent[OF sh[OF that, unfolded Dl_def] r U] .
  have step: "Im (E1 l - G1 l) = 0 \<and> Im (E1 k + G1 k) = 0" if y: "b k = y" "b l = y'" "(y, y') = (2, 3) \<or> (y, y') = (3, 4)" and kA: "k \<in> A" and lA: "l \<in> A" for k l y y'
  proof -
    obtain k1 k2 where q: "k1 \<in> A" "k2 \<in> A" "b k1 = y" "b k2 = y" "E1 k2 = - E1 k1" "G1 k2 = - G1 k1" using pairs[of y] y(3) by auto
    have R: "Im (G1 m * cnj (E1 m)) * Im (E1 l - G1 l) + Im (G1 l * cnj (E1 l)) * Im (E1 m + G1 m) = 0" if m: "m \<in> A" "b m = y" for m
    proof -
      have ml: "m \<noteq> l" using m y by auto
      have cs: "b l = c m \<and> c l = d m \<and> d l = b m" 
      proof -
        have "pairing y (c m) (d m)" "pairing y' (c l) (d l)" using sh[OF m(1)] sh[OF lA] m(2) y(2) unfolding far_shape_def by blast+
        thus ?thesis using y(2,3) m(2) unfolding pairing_def by (elim disjE) simp_all
      qed
      show ?thesis by (rule different_kinds[OF E hh sh[OF m(1)] _ prodn[OF m(1) lA ml]]) (use sh[OF lA] cs in simp)
    qed
    have "Im (G1 k1 * cnj (E1 k1)) * Im (E1 l - G1 l) + Im (G1 l * cnj (E1 l)) * Im (E1 k1 + G1 k1) = 0"
      "Im (G1 k1 * cnj (E1 k1)) * Im (E1 l - G1 l) - Im (G1 l * cnj (E1 l)) * Im (E1 k1 + G1 k1) = 0"
      using R[OF q(1,3)] R[OF q(2,4)] unfolding q(5,6) by (simp_all add: algebra_simps)
    hence "Im (G1 k1 * cnj (E1 k1)) * Im (E1 l - G1 l) = 0" by linarith
    hence 1: "Im (E1 l - G1 l) = 0" using ind[OF q(1)] by (metis mult_eq_0_iff)
    hence "Im (G1 l * cnj (E1 l)) * Im (E1 k + G1 k) = 0" using R[OF kA y(1)] by simp
    hence "Im (E1 k + G1 k) = 0" using ind[OF lA] by (metis mult_eq_0_iff)
    thus ?thesis using 1 by blast
  qed
  obtain k l m where klm: "k \<in> A" "b k = 2" "l \<in> A" "b l = 3" "m \<in> A" "b m = 4" using pairs[of 2] pairs[of 3] pairs[of 4] by auto
  have "Im (E1 l - G1 l) = 0" "Im (E1 l + G1 l) = 0" using step[of k 2 l 3] step[of l 3 m 4] klm by blast+
  hence "Im (E1 l) = 0" "Im (G1 l) = 0" by simp_all
  thus False using ind[OF klm(3)] by simp
qed

end
