theory Axis_Pairs
  imports Seen_From_One
begin

section \<open>The axes of two planes\<close>

subsection \<open>Scalar identities\<close>

lemma unit_product: "cmod z = 1 \<Longrightarrow> z * cnj z = 1" and unit_product': "cmod z = 1 \<Longrightarrow> cnj z * z = 1"
  by (simp_all only: mult.commute[of "cnj z"] complex_norm_square[symmetric]) simp_all

lemma units_same_real_part:
  assumes "cmod u = 1" "cmod v = 1" "Re u = Re v"
  shows "u = v \<or> u = cnj v"
proof -
  have "(Re u)\<^sup>2 + (Im u)\<^sup>2 = 1" "(Re v)\<^sup>2 + (Im v)\<^sup>2 = 1" using assms(1,2) by (simp_all add: cmod_power2[symmetric])
  hence "(Im u)\<^sup>2 = (Im v)\<^sup>2" using assms(3) by simp
  hence "Im u = Im v \<or> Im u = - Im v" by (simp add: power2_eq_iff)
  thus ?thesis using assms(3) by (auto simp: complex_eq_iff)
qed

lemma pair_sum_factor:
  fixes \<beta> S P Q \<psi> :: complex and s m :: real
  assumes P: "cmod P = 1" and Q: "cmod Q = 1" and b: "3 * \<beta> = P + Q" and b0: "\<beta> \<noteq> 0" and nb: "(cmod \<beta>)\<^sup>2 = 4 / 9 * (1 - s\<^sup>2)"
    and S: "cnj \<beta> * S = 2 / 9 * (1 - \<psi>\<^sup>2) + 4 / 9 * of_real s * (\<psi> * of_real m - of_real s)"
    and kind: "(\<exists>\<kappa>. \<psi> = of_real \<kappa> \<and> \<kappa>\<^sup>2 = 1 \<and> m = \<kappa> * s) \<or> (\<exists>\<theta> \<phi>. \<psi> = - cis (\<phi> + \<theta>) \<and> s = cos \<theta> \<and> m = - cos \<phi>)"
  shows "\<exists>X\<in>{P, Q}. S = 1 / 3 * (1 - \<psi>\<^sup>2) * X"
  using kind
proof (elim disjE exE conjE)
  fix \<kappa> assume k: "\<psi> = of_real \<kappa>" "\<kappa>\<^sup>2 = 1" "m = \<kappa> * s"
  have "\<psi>\<^sup>2 = 1" unfolding k(1) of_real_power[symmetric] k(2) by simp
  moreover have "\<psi> * of_real m = of_real (\<kappa>\<^sup>2 * s)" unfolding k(1,3) by (simp add: power2_eq_square)
  ultimately have "cnj \<beta> * S = 0" unfolding S k(2) by simp
  hence "S = 0" using b0 by simp
  thus ?thesis using \<open>\<psi>\<^sup>2 = 1\<close> by auto
next
  fix \<theta> \<phi> assume k: "\<psi> = - cis (\<phi> + \<theta>)" "s = cos \<theta>" "m = - cos \<phi>"
  define f g where "f = cis \<theta>" and "g = cis \<phi>"
  have f: "f * cnj f = 1" and g: "g * cnj g = 1" by (simp_all add: f_def g_def cis_cnj cis_mult)
  have s: "2 * of_real s = f + cnj f" and m: "2 * of_real m = - (g + cnj g)" unfolding k f_def g_def by (simp_all add: complex_eq_iff)
  have p: "\<psi> = - (g * f)" unfolding k f_def g_def by (simp add: cis_mult)
  have "9 * (cnj \<beta> * S) = 2 * (1 - \<psi>\<^sup>2) + (2 * of_real s) * (\<psi> * (2 * of_real m) - 2 * of_real s)"
    unfolding S by (simp add: algebra_simps add_divide_distrib diff_divide_distrib)
  also have "\<dots> = (1 - \<psi>\<^sup>2) * (1 - (cnj f)\<^sup>2)"
    unfolding s m p using f g by algebra
  finally have S': "9 * (cnj \<beta> * S) = (1 - \<psi>\<^sup>2) * (1 - (cnj f)\<^sup>2)" .
  have PP: "P * cnj P = 1" and QQ: "Q * cnj Q = 1" using P Q by (simp_all add: unit_product)
  have "(cmod (P + Q))\<^sup>2 = 4 * (1 - s\<^sup>2)" unfolding b[symmetric] norm_mult power_mult_distrib nb by simp
  hence e: "(P + Q) * cnj (P + Q) = of_real (4 * (1 - s\<^sup>2))" unfolding complex_norm_square[symmetric] by simp
  have "(P + Q) * cnj (P + Q) = 2 + (cnj P * Q + cnj (cnj P * Q))" unfolding complex_cnj_add complex_cnj_mult complex_cnj_cnj using PP QQ by algebra
  hence "complex_of_real (2 + 2 * Re (cnj P * Q)) = of_real (4 * (1 - s\<^sup>2))" unfolding e[symmetric] complex_add_cnj by simp
  hence "Re (cnj P * Q) = 1 - 2 * s\<^sup>2" unfolding of_real_eq_iff by simp
  moreover have "Re (- f\<^sup>2) = 1 - 2 * s\<^sup>2" unfolding k(2) f_def Complex.DeMoivre
    by (simp add: cos_double_cos)
  moreover have "cmod (cnj P * Q) = 1" "cmod (- f\<^sup>2) = 1" using P Q by (simp_all add: norm_mult f_def norm_power)
  ultimately have "cnj P * Q = - f\<^sup>2 \<or> cnj P * Q = cnj (- f\<^sup>2)" using units_same_real_part by metis
  then obtain X where X: "X \<in> {P, Q}" and x: "cnj (P + Q) * X = 1 - (cnj f)\<^sup>2"
  proof (elim disjE)
    assume h: "cnj P * Q = - f\<^sup>2"
    have "cnj Q * P = cnj (cnj P * Q)" by simp
    hence "cnj (P + Q) * P = 1 - (cnj f)\<^sup>2" unfolding h using PP by (simp add: distrib_left mult.commute)
    thus thesis using that by blast
  next
    assume h: "cnj P * Q = cnj (- f\<^sup>2)"
    hence "cnj (P + Q) * Q = 1 - (cnj f)\<^sup>2" using QQ by (simp add: distrib_left mult.commute)
    thus thesis using that by blast
  qed
  have "3 * cnj \<beta> * (3 * S) = (3 * cnj \<beta>) * ((1 - \<psi>\<^sup>2) * X)"
  proof -
    have c: "3 * cnj \<beta> = cnj (P + Q)" unfolding b[symmetric] by simp
    have "3 * cnj \<beta> * (3 * S) = (1 - \<psi>\<^sup>2) * (1 - (cnj f)\<^sup>2)" unfolding S'[symmetric] by simp
    also have "\<dots> = cnj (P + Q) * ((1 - \<psi>\<^sup>2) * X)" unfolding x[symmetric] by (simp only: mult_ac)
    finally show ?thesis unfolding c .
  qed
  hence e: "3 * S = (1 - \<psi>\<^sup>2) * X" using b0 by simp
  have "S = 1 / 3 * (1 - \<psi>\<^sup>2) * X" unfolding mult.assoc e[symmetric] by simp
  thus ?thesis using X by blast
qed

subsection \<open>A linear system for the four products of axes\<close>

text \<open>The numbers \<open>t11\<close>, \<open>t12\<close>, \<open>t21\<close>, \<open>t22\<close> are the products of the axes $a,b$ of one plane with the axes
$a',b'$ of another one.  At most one of them is not zero.\<close>

definition pair_rule :: "real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> complex \<Rightarrow> complex \<Rightarrow> complex \<Rightarrow> complex \<Rightarrow> bool" where
  "pair_rule t11 t12 t21 t22 p q p' q' \<longleftrightarrow>
     (t11 \<noteq> 0 \<longrightarrow> t12 = 0 \<and> t21 = 0 \<and> t22 = 0 \<and> t11 = Re (p * cnj p')) \<and>
     (t12 \<noteq> 0 \<longrightarrow> t11 = 0 \<and> t21 = 0 \<and> t22 = 0 \<and> t12 = Re (p * cnj q')) \<and>
     (t21 \<noteq> 0 \<longrightarrow> t11 = 0 \<and> t12 = 0 \<and> t22 = 0 \<and> t21 = Re (q * cnj p')) \<and>
     (t22 \<noteq> 0 \<longrightarrow> t11 = 0 \<and> t12 = 0 \<and> t21 = 0 \<and> t22 = Re (q * cnj q'))"

lemma real_pair_zero:
  assumes "Im (p * cnj q) \<noteq> 0" "p * of_real x + q * of_real y = 0"
  shows "x = 0 \<and> y = 0"
proof -
  have "Re p * x + Re q * y = 0" "Im p * x + Im q * y = 0" using assms(2) by (simp_all add: complex_eq_iff)
  hence "Im (p * cnj q) * x = 0" "Im (p * cnj q) * y = 0" by (simp_all, algebra+)
  thus ?thesis using assms(1) by simp
qed

lemma linear_system_zero:
  fixes t11 t12 t21 t22 :: real and p q p' q' :: complex
  assumes i: "Im (p * cnj q) \<noteq> 0" "Im (p' * cnj q') \<noteq> 0"
    and 1: "cnj p * (p' * of_real t11 + q' * of_real t12) + cnj q * (p' * of_real t21 + q' * of_real t22) = 0"
    and 2: "p * (p' * of_real t11 + q' * of_real t12) + q * (p' * of_real t21 + q' * of_real t22) = 0"
  shows "t11 = 0 \<and> t12 = 0 \<and> t21 = 0 \<and> t22 = 0"
proof -
  define g h where "g = p' * of_real t11 + q' * of_real t12" and "h = p' * of_real t21 + q' * of_real t22"
  have e: "p * cnj q - cnj p * q \<noteq> 0"
  proof -
    have "p * cnj q - cnj p * q = 2 * \<i> * of_real (Im (p * cnj q))" by (simp add: complex_eq_iff)
    thus ?thesis using i(1) by (simp only: mult_eq_0_iff of_real_eq_0_iff) simp
  qed
  have "(p * cnj q - cnj p * q) * h = 0" "(p * cnj q - cnj p * q) * g = 0"
    using 1 2 unfolding g_def[symmetric] h_def[symmetric] by algebra+
  hence "g = 0" "h = 0" using e by simp_all
  thus ?thesis using real_pair_zero[OF i(2)] unfolding g_def h_def by blast
qed

lemma pair_products:
  fixes t11 t12 t21 t22 :: real and p q p' q' \<psi> X Y :: complex
  assumes u: "cmod p = 1" "cmod q = 1" "cmod p' = 1" "cmod q' = 1" "cmod \<psi> = 1" and i: "Im (p * cnj q) \<noteq> 0" "Im (p' * cnj q') \<noteq> 0"
    and 1: "2 * (cnj p * (p' * of_real t11 + q' * of_real t12) + cnj q * (p' * of_real t21 + q' * of_real t22)) = 1 - \<psi>\<^sup>2"
    and 2: "2 * (p * (p' * of_real t11 + q' * of_real t12) + q * (p' * of_real t21 + q' * of_real t22)) = (1 - \<psi>\<^sup>2) * X"
    and X: "X \<in> {p\<^sup>2, q\<^sup>2}" and Y: "Y \<in> {p'\<^sup>2, q'\<^sup>2}" and XY: "(1 - \<psi>\<^sup>2) * X = (1 - (cnj \<psi>)\<^sup>2) * Y"
  shows "pair_rule t11 t12 t21 t22 p q p' q'"
proof (cases "\<psi>\<^sup>2 = 1")
  case True
  have "t11 = 0 \<and> t12 = 0 \<and> t21 = 0 \<and> t22 = 0"
    by (rule linear_system_zero[OF i]) (use 1 2 in \<open>simp_all only: True diff_self mult_zero_left mult_eq_0_iff\<close>, simp_all)
  thus ?thesis by (simp add: pair_rule_def)
next
  case False
  have pp: "\<psi> * cnj \<psi> = 1" using u(5) by (rule unit_product)
  have "- \<psi>\<^sup>2 * ((1 - \<psi>\<^sup>2) * X) = (1 - \<psi>\<^sup>2) * Y" unfolding XY using pp by algebra
  hence e: "(1 - \<psi>\<^sup>2) * Y = (1 - \<psi>\<^sup>2) * (- \<psi>\<^sup>2 * X)" by (simp only: mult.left_commute)
  have Y': "Y = - \<psi>\<^sup>2 * X" by (rule mult_left_cancel[THEN iffD1, OF _ e]) (use False in simp)
  have key: "2 * (cnj x * y * of_real (Re (x * cnj y))) = 1 - \<psi>\<^sup>2 \<and> 2 * (x * y * of_real (Re (x * cnj y))) = (1 - \<psi>\<^sup>2) * X"
    if x: "cmod x = 1" "x\<^sup>2 = X" and y: "cmod y = 1" "y\<^sup>2 = Y" for x y
  proof -
    have xx: "x * cnj x = 1" and yy: "y * cnj y = 1" using x y by (simp_all add: unit_product)
    have r: "2 * complex_of_real (Re (x * cnj y)) = x * cnj y + cnj x * y" by (simp add: complex_eq_iff)
    have "2 * (cnj x * y * of_real (Re (x * cnj y))) = cnj x * y * (2 * of_real (Re (x * cnj y)))" by simp
    also have "\<dots> = 1 - \<psi>\<^sup>2" unfolding r using xx yy x(2) y(2) Y' by algebra
    finally have a: "2 * (cnj x * y * of_real (Re (x * cnj y))) = 1 - \<psi>\<^sup>2" .
    have "2 * (x * y * of_real (Re (x * cnj y))) = x\<^sup>2 * (2 * (cnj x * y * of_real (Re (x * cnj y))))"
      using xx by algebra
    thus ?thesis unfolding a x(2) by (simp add: mult.commute)
  qed
  note D = linear_system_zero[OF i]
  consider "X = p\<^sup>2" "Y = p'\<^sup>2" | "X = p\<^sup>2" "Y = q'\<^sup>2" | "X = q\<^sup>2" "Y = p'\<^sup>2" | "X = q\<^sup>2" "Y = q'\<^sup>2" using X Y by blast
  thus ?thesis
  proof cases
    case 1
    note k = key[OF u(1) 1(1)[symmetric] u(3) 1(2)[symmetric]]
    have "t11 - Re (p * cnj p') = 0 \<and> t12 = 0 \<and> t21 = 0 \<and> t22 = 0"
      by (rule D) (use assms(8,9) k in \<open>simp_all only: of_real_diff\<close>, algebra+)
    thus ?thesis by (simp add: pair_rule_def)
  next
    case 2
    note k = key[OF u(1) 2(1)[symmetric] u(4) 2(2)[symmetric]]
    have "t11 = 0 \<and> t12 - Re (p * cnj q') = 0 \<and> t21 = 0 \<and> t22 = 0"
      by (rule D) (use assms(8,9) k in \<open>simp_all only: of_real_diff\<close>, algebra+)
    thus ?thesis by (simp add: pair_rule_def)
  next
    case 3
    note k = key[OF u(2) 3(1)[symmetric] u(3) 3(2)[symmetric]]
    have "t11 = 0 \<and> t12 = 0 \<and> t21 - Re (q * cnj p') = 0 \<and> t22 = 0"
      by (rule D) (use assms(8,9) k in \<open>simp_all only: of_real_diff\<close>, algebra+)
    thus ?thesis by (simp add: pair_rule_def)
  next
    case 4
    note k = key[OF u(2) 4(1)[symmetric] u(4) 4(2)[symmetric]]
    have "t11 = 0 \<and> t12 = 0 \<and> t21 = 0 \<and> t22 - Re (q * cnj q') = 0"
      by (rule D) (use assms(8,9) k in \<open>simp_all only: of_real_diff\<close>, algebra+)
    thus ?thesis by (simp add: pair_rule_def)
  qed
qed

end
