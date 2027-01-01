theory Dimension_Two
  imports Two_Value_Orbits Rank_Lower_Bound
begin

section \<open>Dimension two\<close>

text \<open>The orbit of a pair of vectors with Bloch vectors $(X,Y,Z)$ and $(X',Y',Z')$ is a decomposition if
$XX'=YY'=ZZ'=\tau$.\<close>

lemma bloch_sum:
  fixes X Y Z X' Y' Z' t :: real
  assumes G: "binary_group p (z :: 2) \<omega>" and s: "X\<^sup>2 + Y\<^sup>2 + Z\<^sup>2 = 1" "X'\<^sup>2 + Y'\<^sup>2 + Z'\<^sup>2 = 1" and Z: "Z < 1" "Z' < 1"
    and p: "X * X' = \<tau>" "Y * Y' = \<tau>" "Z * Z' = \<tau>" and t: "t = (2 + t) * \<tau>" "2 + t > 0"
  defines "r \<equiv> 1 / (1 - Z)" and "r' \<equiv> 1 / (1 - Z')"
  shows "depolarizing_map t M = (\<Sum>(a, b)\<in>UNIV. (let R = sqrt ((real CARD(2) + t) / real CARD(2)) *\<^sub>R
      outer (pauli_orbit p \<omega> a b ((1 / sqrt (2 * r)) *\<^sub>R special_vector z (Complex (X * r - 1) (Y * r))))
        (pauli_orbit p \<omega> a b ((1 / sqrt (2 * r')) *\<^sub>R special_vector z (Complex (X' * r' - 1) (Y' * r')))) in R ** M ** adj R))"
proof -
  have r: "r * (1 - Z) = 1" "r' * (1 - Z') = 1" "r > 0" "r' > 0" using Z by (simp_all add: r_def r'_def)
  let ?c = "Complex (X * r - 1) (Y * r)" and ?c' = "Complex (X' * r' - 1) (Y' * r')"
  have n: "2 * (X * r - 1) + ((X * r - 1)\<^sup>2 + (Y * r)\<^sup>2) = 2 * Z * r" using s(1) r(1) by algebra
  have n': "2 * (X' * r' - 1) + ((X' * r' - 1)\<^sup>2 + (Y' * r')\<^sup>2) = 2 * Z' * r'" using s(2) r(2) by algebra
  show ?thesis
  proof (rule special_vector_sum[OF G, where c = ?c and c' = ?c' and K = "4 * \<tau> * (r * r')" and N = "2 * r" and N' = "2 * r'"])
    show "(2 * Re ?c + (cmod ?c)\<^sup>2) * (2 * Re ?c' + (cmod ?c')\<^sup>2) = 4 * \<tau> * (r * r')"
      unfolding cmod_power2 complex.sel n n' p(3)[symmetric] by (simp only: mult_ac)
    show "(real CARD(2) + 2 * Re ?c) * (real CARD(2) + 2 * Re ?c') = 4 * \<tau> * (r * r')" using p(1) by simp
    show "4 * Im ?c * Im ?c' = 4 * \<tau> * (r * r')" unfolding complex.sel p(2)[symmetric] by (simp only: mult_ac)
    show "2 * r = real CARD(2) + 2 * Re ?c + (cmod ?c)\<^sup>2" unfolding cmod_power2 complex.sel using n r(1) by simp algebra
    show "2 * r' = real CARD(2) + 2 * Re ?c' + (cmod ?c')\<^sup>2" unfolding cmod_power2 complex.sel using n' r(2) by simp algebra
    show "2 * r > 0" "2 * r' > 0" "real CARD(2) + t > 0" using r t by simp_all
    show "t * (2 * r * (2 * r')) = (real CARD(2) + t) * (4 * \<tau> * (r * r'))" using t(1) by simp
  next
    assume "\<exists>a b. a \<noteq> z \<and> b \<noteq> z \<and> \<omega> b a = 1"
    then obtain a b where ab: "a \<noteq> z" "b \<noteq> z" "\<omega> b a = 1" by blast
    have two: "u = z \<or> u = v" if "v \<noteq> z" for u v :: 2 using that exhaust_2[of u] exhaust_2[of v] exhaust_2[of z] by metis
    obtain b' where b': "\<omega> b' a = - 1" using binary_groupD(8)[OF G ab(1)] by blast
    have "\<omega> z a = 1" using binary_groupD(5)[OF G, of a z z] binary_groupD(3)[OF G, of z] binary_groupD(7)[OF G, of z a] binary_groupD(6)[OF G, of a z] by auto
    hence "b' = b" using b' two[OF ab(2), of b'] by auto
    thus "4 * Re ?c * Re ?c' = 4 * \<tau> * (r * r')" using b' ab(3) by simp
  qed
qed


lemma bloch_decomposition:
  fixes X Y Z X' Y' Z' t :: real
  assumes s: "X\<^sup>2 + Y\<^sup>2 + Z\<^sup>2 = 1" "X'\<^sup>2 + Y'\<^sup>2 + Z'\<^sup>2 = 1" and Z: "Z < 1" "Z' < 1"
    and p: "X * X' = \<tau>" "Y * Y' = \<tau>" "Z * Z' = \<tau>" and t: "t = (2 + t) * \<tau>" "2 + t > 0"
  shows "\<exists>Rs :: (complex ^ 2 ^ 2) list. length Rs = CARD(2) * CARD(2) \<and> rank_one_kraus (depolarizing_map t) Rs"
proof -
  have "CARD(2) = 2 ^ 1" by simp
  then obtain p and z :: 2 and \<omega> where G: "binary_group p z \<omega>" using binary_group_exists by blast
  define r r' where "r = 1 / (1 - Z)" and "r' = 1 / (1 - Z')"
  have r: "r * (1 - Z) = 1" "r' * (1 - Z') = 1" "r > 0" "r' > 0" using Z by (simp_all add: r_def r'_def)
  let ?c = "Complex (X * r - 1) (Y * r)" and ?c' = "Complex (X' * r' - 1) (Y' * r')"
  have n: "2 * (X * r - 1) + ((X * r - 1)\<^sup>2 + (Y * r)\<^sup>2) = 2 * Z * r" using s(1) r(1) by algebra
  have n': "2 * (X' * r' - 1) + ((X' * r' - 1)\<^sup>2 + (Y' * r')\<^sup>2) = 2 * Z' * r'" using s(2) r(2) by algebra
  show ?thesis
  proof (rule special_vector_decomposition[OF G, where c = ?c and c' = ?c' and K = "4 * \<tau> * (r * r')" and N = "2 * r" and N' = "2 * r'"])
    show "(2 * Re ?c + (cmod ?c)\<^sup>2) * (2 * Re ?c' + (cmod ?c')\<^sup>2) = 4 * \<tau> * (r * r')"
      unfolding cmod_power2 complex.sel n n' p(3)[symmetric] by (simp only: mult_ac)
    show "(real CARD(2) + 2 * Re ?c) * (real CARD(2) + 2 * Re ?c') = 4 * \<tau> * (r * r')" using p(1) by simp
    show "4 * Im ?c * Im ?c' = 4 * \<tau> * (r * r')" unfolding complex.sel p(2)[symmetric] by (simp only: mult_ac)
    show "2 * r = real CARD(2) + 2 * Re ?c + (cmod ?c)\<^sup>2" unfolding cmod_power2 complex.sel using n r(1) by simp algebra
    show "2 * r' = real CARD(2) + 2 * Re ?c' + (cmod ?c')\<^sup>2" unfolding cmod_power2 complex.sel using n' r(2) by simp algebra
    show "2 * r > 0" "2 * r' > 0" "real CARD(2) + t > 0" using r t by simp_all
    show "t * (2 * r * (2 * r')) = (real CARD(2) + t) * (4 * \<tau> * (r * r'))" using t(1) by simp
  next
    assume "\<exists>a b. a \<noteq> z \<and> b \<noteq> z \<and> \<omega> b a = 1"
    then obtain a b where ab: "a \<noteq> z" "b \<noteq> z" "\<omega> b a = 1" by blast
    have two: "u = z \<or> u = v" if "v \<noteq> z" for u v :: 2 using that exhaust_2[of u] exhaust_2[of v] exhaust_2[of z] by metis
    obtain b' where b': "\<omega> b' a = - 1" using binary_groupD(8)[OF G ab(1)] by blast
    have "\<omega> z a = 1" using binary_groupD(5)[OF G, of a z z] binary_groupD(3)[OF G, of z] binary_groupD(7)[OF G, of z a] binary_groupD(6)[OF G, of a z] by auto
    hence "b' = b" using b' two[OF ab(2), of b'] by auto
    thus "4 * Re ?c * Re ?c' = 4 * \<tau> * (r * r')" using b' ab(3) by simp
  qed
qed

definition bloch_tau :: "real \<Rightarrow> real" where "bloch_tau t = t / (2 + t)"

definition bloch_u2 :: "real \<Rightarrow> real" where
  "bloch_u2 t = (1 + 3 * (bloch_tau t)\<^sup>2 + sqrt ((1 - (bloch_tau t)\<^sup>2) * (1 - 9 * (bloch_tau t)\<^sup>2))) / 4"

definition bloch_v :: "real \<Rightarrow> real" where "bloch_v t = (if t < 0 then - 1 else 1) * sqrt (1 - 2 * bloch_u2 t)"

definition bloch_v' :: "real \<Rightarrow> real" where "bloch_v' t = sqrt (1 - 2 * ((bloch_tau t)\<^sup>2 / bloch_u2 t))"

lemma bloch_parameters:
  assumes t: "- 1 / 2 \<le> t" "t \<le> 1"
  defines "\<tau> \<equiv> bloch_tau t" and "u \<equiv> sqrt (bloch_u2 t)" and "v \<equiv> bloch_v t" and "v' \<equiv> bloch_v' t"
  shows "2 + t > 0" "t = (2 + t) * \<tau>" "1 / 2 \<le> u" "u < 1" "\<tau> / u < 1" "v\<^sup>2 + u\<^sup>2 + u\<^sup>2 = 1" "v'\<^sup>2 + (\<tau> / u)\<^sup>2 + (\<tau> / u)\<^sup>2 = 1"
    "v * v' = \<tau>" "u * (\<tau> / u) = \<tau>" "1 / 4 \<le> bloch_u2 t" "bloch_u2 t \<le> 1 / 2"
proof -
  have \<tau>_def: "\<tau> = t / (2 + t)" unfolding assms(3) bloch_tau_def ..
  have p: "2 + t > 0" and tt: "t = (2 + t) * \<tau>" using t by (simp_all add: \<tau>_def)
  have ta: "- 1 / 3 \<le> \<tau>" "\<tau> \<le> 1 / 3" using t p by (simp_all add: \<tau>_def field_simps)
  define w where "w = (1 - \<tau>\<^sup>2) * (1 - 9 * \<tau>\<^sup>2)"
  have t9: "9 * \<tau>\<^sup>2 \<le> 1"
  proof -
    have "0 \<le> (1 / 3 - \<tau>) * (1 / 3 + \<tau>)" using ta by simp
    thus ?thesis by (simp add: algebra_simps power2_eq_square)
  qed
  have w: "0 \<le> w" using t9 unfolding w_def by (intro mult_nonneg_nonneg) simp_all
  define u2 where u2_eq: "u2 = bloch_u2 t"
  have u2_def: "u2 = (1 + 3 * \<tau>\<^sup>2 + sqrt w) / 4" unfolding u2_eq w_def assms(3) bloch_u2_def ..
  have root: "2 * u2\<^sup>2 - (1 + 3 * \<tau>\<^sup>2) * u2 + 2 * \<tau>\<^sup>2 = 0"
  proof -
    have "4 * u2 - (1 + 3 * \<tau>\<^sup>2) = sqrt w" unfolding u2_def by (simp add: field_simps)
    hence "(4 * u2 - (1 + 3 * \<tau>\<^sup>2))\<^sup>2 = w" using w by simp
    thus ?thesis unfolding w_def by algebra
  qed
  have u2: "1 / 4 \<le> u2" using w by (simp add: u2_def)
  have "w \<le> (1 - 3 * \<tau>\<^sup>2)\<^sup>2" unfolding w_def by (simp add: power2_eq_square algebra_simps)
  hence "sqrt w \<le> 1 - 3 * \<tau>\<^sup>2" using t9 by (intro real_le_lsqrt) simp_all
  hence u2': "u2 \<le> 1 / 2" by (simp add: u2_def)
  have u_def: "u = sqrt u2" unfolding assms(4) u2_eq ..
  have u: "u > 0" "u\<^sup>2 = u2" using u2 by (simp_all add: u_def)
  have v_def: "v = (if t < 0 then - 1 else 1) * sqrt (1 - 2 * u2)" and v'_def: "v' = sqrt (1 - 2 * (\<tau>\<^sup>2 / u2))"
    unfolding assms(3,5,6) bloch_v_def bloch_v'_def u2_eq by (rule refl)+
  have q: "2 * u2 + 2 * (\<tau>\<^sup>2 / u2) = 1 + 3 * \<tau>\<^sup>2"
  proof -
    have "(2 * u2 + 2 * (\<tau>\<^sup>2 / u2)) * u2 = (1 + 3 * \<tau>\<^sup>2) * u2" using root u2 by (simp add: field_simps power2_eq_square)
    thus ?thesis using u2 by simp
  qed
  have v2: "v\<^sup>2 = 1 - 2 * u2" using u2' by (simp add: v_def power_mult_distrib)
  have nn: "0 \<le> 1 - 2 * (\<tau>\<^sup>2 / u2)" using q u2 t9 by linarith
  have v'2: "v'\<^sup>2 = 1 - 2 * (\<tau>\<^sup>2 / u2)" using nn by (simp add: v'_def)
  have vv: "v * v' = \<tau>"
  proof -
    have "(1 - 2 * u2) * (1 - 2 * (\<tau>\<^sup>2 / u2)) = \<tau>\<^sup>2"
    proof -
      have "u2 * (\<tau>\<^sup>2 / u2) = \<tau>\<^sup>2" using u2 by simp
      thus ?thesis using q by algebra
    qed
    hence "sqrt (1 - 2 * u2) * v' = \<bar>\<tau>\<bar>" unfolding v'_def real_sqrt_mult[symmetric] by simp
    moreover have "\<tau> < 0 \<longleftrightarrow> t < 0" using p by (simp add: \<tau>_def divide_less_0_iff)
    ultimately show ?thesis by (cases "t < 0") (simp_all add: v_def)
  qed
  have half: "1 / 2 \<le> u" unfolding u_def using u2 by (intro real_le_rsqrt) (simp add: power2_eq_square)
  show "2 + t > 0" "t = (2 + t) * \<tau>" "1 / 2 \<le> u" "v * v' = \<tau>" "u * (\<tau> / u) = \<tau>" using p tt half vv u(1) by simp_all
  show "u < 1" unfolding u_def using u2' by simp
  show "\<tau> / u < 1" using half ta u(1) by (simp add: field_simps)
  show "v\<^sup>2 + u\<^sup>2 + u\<^sup>2 = 1" "v'\<^sup>2 + (\<tau> / u)\<^sup>2 + (\<tau> / u)\<^sup>2 = 1" unfolding v2 v'2 power_divide u(2) by simp_all
  show "1 / 4 \<le> bloch_u2 t" "bloch_u2 t \<le> 1 / 2" using u2 u2' unfolding u2_eq by simp_all
qed

theorem entanglement_breaking_rank_two:
  assumes t: "- 1 / 2 \<le> t" "t \<le> 1"
  shows "entanglement_breaking_rank (depolarizing_map t :: complex ^ 2 ^ 2 \<Rightarrow> _) = 4"
proof -
  note P = bloch_parameters[OF t]
  obtain Rs :: "(complex ^ 2 ^ 2) list" where "length Rs = CARD(2) * CARD(2)" "rank_one_kraus (depolarizing_map t) Rs"
    using bloch_decomposition[OF P(6,7,4,5,8,9,9,2,1)] by blast
  from entanglement_breaking_rank_square[OF this(2,1)] P(1) show ?thesis by simp
qed

end
