theory Cycle_Channels
  imports Common_Outputs
begin

section \<open>Two cycles of coprime lengths\<close>

text \<open>The relations agree for all $k\le ab$ and differ afterwards.\<close>

lemma dvd_from_mod: "(1 mod a + \<sigma>) mod a = 0 \<Longrightarrow> a dvd Suc \<sigma>" for a \<sigma> :: nat
  by (metis mod_add_left_eq mod_0_imp_dvd plus_1_eq_Suc)

lemma last_cycle_shift:
  fixes b k \<sigma> c :: nat
  assumes "\<sigma> < k" "(k - \<sigma> - 1) mod b = (c + k) mod b"
  shows "b dvd Suc \<sigma> + c"
proof -
  have "[k - \<sigma> - 1 + Suc \<sigma> = c + k + Suc \<sigma>] (mod b)" using assms(2) by (intro cong_add) (simp_all add: cong_def)
  moreover have "k - \<sigma> - 1 + Suc \<sigma> = k" using assms(1) by simp
  ultimately have "[0 + k = (Suc \<sigma> + c) + k] (mod b)" by (simp add: ac_simps)
  hence "[0 = Suc \<sigma> + c] (mod b)" by (simp only: cong_add_rcancel_nat)
  thus ?thesis by (simp add: cong_def mod_eq_0_iff_dvd)
qed

lemma last_cycle_shift_converse:
  fixes b k \<sigma> c :: nat
  assumes "\<sigma> < k" "b dvd Suc \<sigma> + c"
  shows "(k - \<sigma> - 1) mod b = (c + k) mod b"
proof -
  have "c + k = (k - \<sigma> - 1) + (Suc \<sigma> + c)" using assms(1) by simp
  thus ?thesis using assms(2) by (metis mod_add_right_eq mod_0_imp_dvd add.right_neutral dvd_imp_mod_0)
qed

lemma first_construction_agrees:
  assumes ab: "a \<ge> 1" "b \<ge> 1" "coprime a b" and k: "Suc k \<le> a * b"
    and x: "x \<in> symbols a b True" and y: "y \<in> symbols a b True"
  defines "J \<equiv> {j. 0 < j \<and> j < b}"
  shows "common_output (arrow a b J True True) (Suc k) x y \<longleftrightarrow> common_output (arrow a b J True False) (Suc k) x y"
proof (rule compare_common_outputs[OF _ x y])
  let ?E = "arrow a b J True False"
  have one: "1 mod a < a" using ab by simp
  have TR: "(?E ^^ Suc k) T R" unfolding relpowp_Suc_first by (rule exI[of _ R]) (simp add: cycle_r)
  thus "\<exists>z. (?E ^^ Suc k) T z" by blast
  fix x z assume x: "x \<in> symbols a b True" "x \<noteq> T" and p1: "(?E ^^ k) (P (1 mod a)) z" and xz: "(?E ^^ Suc k) x z"
  show "common_output ?E (Suc k) T x"
  proof (cases x)
    case (P i)
    have i: "i < a" using x P by (auto simp: symbols_def)
    show ?thesis
    proof (cases "i = 0")
      case True
      have "(?E ^^ Suc k) x R" unfolding relpowp_Suc_first P by (rule exI[of _ R]) (simp add: cycle_r True)
      thus ?thesis using TR unfolding common_output_def by blast
    next
      case False
      have s: "(?E ^^ Suc k) x w \<longleftrightarrow> (?E ^^ k) (P (Suc i mod a)) w" for w unfolding relpowp_Suc_first P using False by simp
      have si: "Suc i mod a < a" using i by simp
      have "\<exists>\<sigma><k. (Suc i mod a + \<sigma>) mod a = 0"
      proof (cases z)
        case (P n)
        have "(1 mod a + k) mod a = (Suc i mod a + k) mod a"
          using p1 xz unfolding s P cycle_p_P[OF one] cycle_p_P[OF si] by simp
        hence "[1 + k = Suc i + k] (mod a)" unfolding cong_def by (simp only: mod_add_left_eq)
        hence "[1 = Suc i] (mod a)" by (simp only: cong_add_rcancel_nat)
        hence "[0 = i] (mod a)" using cong_add_rcancel_nat[of 0 1 i a] by simp
        hence "i = 0" using i by (simp add: cong_def)
        thus ?thesis using False by simp
      next
        case (Q n)
        have "\<exists>\<sigma><k. (Suc i mod a + \<sigma>) mod a = 0 \<and> n = (k - \<sigma> - 1) mod b" using xz unfolding s Q cycle_p_Q[OF si] .
        then obtain \<sigma> where "\<sigma> < k" "(Suc i mod a + \<sigma>) mod a = 0" by (elim exE conjE)
        thus ?thesis by (intro exI conjI)
      next
        case R thus ?thesis using xz unfolding s R cycle_p_R[OF si] by blast
      next
        case T thus ?thesis using xz unfolding s T using cycle_p_T by blast
      qed
      hence "(?E ^^ Suc k) x R" unfolding s cycle_p_R[OF si] by simp
      thus ?thesis using TR unfolding common_output_def by blast
    qed
  next
    case (Q j)
    have j: "j < b" using x Q by (auto simp: symbols_def)
    have s: "(?E ^^ Suc k) x w \<longleftrightarrow> (?E ^^ k) (Q (Suc j mod b)) w" for w unfolding relpowp_Suc_first Q by simp
    show ?thesis
    proof (cases "Suc j mod b = 0")
      case False
      hence "arrow a b J True False T (Q (Suc j mod b))" using j by (simp add: J_def)
      hence "(?E ^^ Suc k) T (Q ((Suc j mod b + k) mod b))" unfolding relpowp_Suc_first using cycle_q[of "Suc j mod b" b] j by (metis mod_less_divisor ab(2) less_le_trans zero_less_one)
      moreover have "(?E ^^ Suc k) x (Q ((Suc j mod b + k) mod b))" unfolding s using j by (subst cycle_q) simp_all
      ultimately show ?thesis unfolding common_output_def by blast
    next
      case True
      have "z = Q (k mod b)" using xz unfolding s True using ab by (subst (asm) cycle_q) simp_all
      hence "\<exists>\<sigma><k. (1 mod a + \<sigma>) mod a = 0 \<and> k mod b = (k - \<sigma> - 1) mod b" using p1 by (simp only: cycle_p_Q[OF one])
      then obtain \<sigma> where \<sigma>: "\<sigma> < k" "(1 mod a + \<sigma>) mod a = 0" "k mod b = (k - \<sigma> - 1) mod b" by (elim exE conjE)
      have "a dvd Suc \<sigma>" using \<sigma>(2) by (rule dvd_from_mod)
      moreover have "b dvd Suc \<sigma>" using last_cycle_shift[of \<sigma> k b 0] \<sigma> by simp
      ultimately have "a * b dvd Suc \<sigma>" using ab(3) by (intro divides_mult)
      hence "a * b \<le> Suc \<sigma>" by (intro dvd_imp_le) simp_all
      thus ?thesis using \<sigma>(1) k by simp
    qed
  next
    case R
    have "(?E ^^ Suc k) x R" unfolding R cycle_r ..
    thus ?thesis using TR unfolding common_output_def by blast
  next
    case T thus ?thesis using x by simp
  qed
qed

lemma first_construction_differs:
  assumes ab: "a \<ge> 1" "b \<ge> 1" and k: "a * b < k"
  defines "J \<equiv> {j. 0 < j \<and> j < b}"
  shows "common_output (arrow a b J True True) k T (Q (b - 1))" "\<not> common_output (arrow a b J True False) k T (Q (b - 1))"
proof -
  obtain n where n: "k = Suc n" using k by (metis less_imp_Suc_add)
  have one: "1 mod a < a" and b0: "0 < b" using ab by simp_all
  have q: "(arrow a b J True e ^^ Suc n) (Q (b - 1)) w \<longleftrightarrow> w = Q (n mod b)" for w e
    unfolding relpowp_Suc_first using ab by (simp add: cycle_q[OF b0])
  let ?\<sigma> = "a * b - 1"
  have ab1: "a * b \<ge> 1" using ab by (simp add: Suc_le_eq)
  have "(1 mod a + ?\<sigma>) mod a = 0"
  proof -
    have "(1 mod a + ?\<sigma>) mod a = (1 + ?\<sigma>) mod a" by (rule mod_add_left_eq)
    thus ?thesis using ab1 by simp
  qed
  moreover have l: "?\<sigma> < n" using k n ab1 by linarith
  moreover have "b dvd Suc ?\<sigma> + 0" using ab1 by simp
  hence "n mod b = (n - ?\<sigma> - 1) mod b" using last_cycle_shift_converse[OF l, of b 0] by simp
  ultimately have "(arrow a b J True False ^^ n) (P (1 mod a)) (Q (n mod b))" unfolding cycle_p_Q[OF one] by (intro exI conjI)
  hence "(arrow a b J True True ^^ Suc n) T (Q (n mod b))" unfolding arrow_from_T by blast
  thus "common_output (arrow a b J True True) k T (Q (b - 1))" unfolding n common_output_def using q by blast
  show "\<not> common_output (arrow a b J True False) k T (Q (b - 1))"
  proof
    assume "common_output (arrow a b J True False) k T (Q (b - 1))"
    hence "(arrow a b J True False ^^ Suc n) T (Q (n mod b))" unfolding n common_output_def q by blast
    then consider j where "j \<in> J" "(arrow a b J True False ^^ n) (Q j) (Q (n mod b))" | "(arrow a b J True False ^^ n) R (Q (n mod b))"
      unfolding relpowp_Suc_first by auto
    thus False
    proof cases
      case 1
      hence j: "0 < j" "j < b" by (simp_all add: J_def)
      have "[0 + n = j + n] (mod b)" using 1(2) unfolding cycle_q[OF j(2)] by (simp add: cong_def)
      hence "[0 = j] (mod b)" by (simp only: cong_add_rcancel_nat)
      thus False using j by (simp add: cong_def)
    next
      case 2 thus False unfolding cycle_r by simp
    qed
  qed
qed

subsection \<open>The construction without the symbol r\<close>

lemma second_construction_agrees:
  assumes ab: "a \<ge> 1" "a < b" "coprime a b" and k: "Suc k \<le> a * (b - 1)"
    and x: "x \<in> symbols a b False" and y: "y \<in> symbols a b False"
  defines "J \<equiv> {j. j < b \<and> j \<noteq> a}"
  shows "common_output (arrow a b J False True) (Suc k) x y \<longleftrightarrow> common_output (arrow a b J False False) (Suc k) x y"
proof (rule compare_common_outputs[OF _ x y])
  let ?E = "arrow a b J False False"
  have one: "1 mod a < a" and b0: "0 < b" using ab by simp_all
  have TQ: "(?E ^^ Suc k) T (Q ((j + k) mod b))" if "j < b" "j \<noteq> a" for j
    unfolding relpowp_Suc_first by (rule exI[of _ "Q j"]) (simp add: cycle_q[OF that(1)] J_def that)
  have TQ0: "(?E ^^ Suc k) T (Q ((0 + k) mod b))" by (rule TQ) (use ab in simp_all)
  thus "\<exists>z. (?E ^^ Suc k) T z" by (rule exI)
  fix x z assume x: "x \<in> symbols a b False" "x \<noteq> T" and p1: "(?E ^^ k) (P (1 mod a)) z" and xz: "(?E ^^ Suc k) x z"
  show "common_output ?E (Suc k) T x"
  proof (cases x)
    case (P i)
    have i: "i < a" using x P by (auto simp: symbols_def)
    show ?thesis
    proof (cases "i = 0")
      case True
      have "(?E ^^ Suc k) x (Q ((0 + k) mod b))" unfolding relpowp_Suc_first P by (rule exI[of _ "Q 0"]) (simp add: cycle_q[OF b0] True)
      thus ?thesis using TQ0 unfolding common_output_def by blast
    next
      case False
      have s: "(?E ^^ Suc k) x w \<longleftrightarrow> (?E ^^ k) (P (Suc i mod a)) w" for w unfolding relpowp_Suc_first P using False by simp
      have si: "Suc i mod a < a" using i by simp
      have meet: "common_output ?E (Suc k) T x" if t: "\<tau> < k" "(Suc i mod a + \<tau>) mod a = 0" "\<not> b dvd Suc \<tau> + a" for \<tau>
      proof -
        define j where "j = (b - Suc \<tau> mod b) mod b"
        have jb: "j < b" using b0 by (simp add: j_def)
        have d: "b dvd Suc \<tau> + j"
        proof -
          have "(Suc \<tau> + j) mod b = (Suc \<tau> + (b - Suc \<tau> mod b)) mod b" unfolding j_def by (rule mod_add_right_eq)
          also have "\<dots> = (Suc \<tau> mod b + (b - Suc \<tau> mod b)) mod b" by (rule mod_add_left_eq[symmetric])
          also have "\<dots> = 0" using mod_less_divisor[OF b0, of "Suc \<tau>"] by simp
          finally show ?thesis by (rule mod_0_imp_dvd)
        qed
        hence "j \<noteq> a" using t(3) by blast
        moreover have "(k - \<tau> - 1) mod b = (j + k) mod b" by (rule last_cycle_shift_converse[OF t(1) d])
        hence "(?E ^^ Suc k) x (Q ((j + k) mod b))" unfolding s cycle_p_Q[OF si] using t(1,2) by metis
        ultimately show ?thesis using TQ[OF jb] unfolding common_output_def by blast
      qed
      have two: "common_output ?E (Suc k) T x" if t: "\<tau> < k" "\<tau> + a < k" "(Suc i mod a + \<tau>) mod a = 0" for \<tau>
      proof (cases "b dvd Suc \<tau> + a")
        case F: False thus ?thesis using meet[OF t(1,3)] by blast
      next
        case True
        have nd: "\<not> b dvd Suc (\<tau> + a) + a"
        proof
          assume "b dvd Suc (\<tau> + a) + a"
          hence "b dvd (Suc \<tau> + a) + a" by simp
          hence "b dvd a" using True by (simp only: dvd_add_right_iff)
          thus False using ab by (auto dest: dvd_imp_le)
        qed
        have "(Suc i mod a + (\<tau> + a)) mod a = 0" using t(3) by (simp add: add.assoc[symmetric])
        from meet[OF t(2) this nd] show ?thesis .
      qed
      show ?thesis
      proof (cases z)
        case (P n)
        have "(1 mod a + k) mod a = (Suc i mod a + k) mod a"
          using p1 xz unfolding s P cycle_p_P[OF one] cycle_p_P[OF si] by simp
        hence "[1 + k = Suc i + k] (mod a)" unfolding cong_def by (simp only: mod_add_left_eq)
        hence "[1 = Suc i] (mod a)" by (simp only: cong_add_rcancel_nat)
        hence "[0 = i] (mod a)" using cong_add_rcancel_nat[of 0 1 i a] by simp
        hence "i = 0" using i by (simp add: cong_def)
        thus ?thesis using False by simp
      next
        case (Q n)
        have "\<exists>\<sigma><k. (1 mod a + \<sigma>) mod a = 0 \<and> n = (k - \<sigma> - 1) mod b" using p1 unfolding Q cycle_p_Q[OF one] .
        then obtain \<sigma> where \<sigma>: "\<sigma> < k" "(1 mod a + \<sigma>) mod a = 0" "n = (k - \<sigma> - 1) mod b" by (elim exE conjE)
        have "\<exists>\<tau><k. (Suc i mod a + \<tau>) mod a = 0 \<and> n = (k - \<tau> - 1) mod b" using xz unfolding s Q cycle_p_Q[OF si] .
        then obtain \<tau> where \<tau>: "\<tau> < k" "(Suc i mod a + \<tau>) mod a = 0" "n = (k - \<tau> - 1) mod b" by (elim exE conjE)
        have ne: "\<sigma> \<noteq> \<tau>"
        proof
          assume "\<sigma> = \<tau>"
          hence "(1 + \<tau>) mod a = (Suc i + \<tau>) mod a" using \<sigma>(2) \<tau>(2) by (simp only: mod_add_left_eq)
          hence "[1 + \<tau> = Suc i + \<tau>] (mod a)" by (simp only: cong_def)
          hence "[1 = Suc i] (mod a)" by (simp only: cong_add_rcancel_nat)
          hence "[0 = i] (mod a)" using cong_add_rcancel_nat[of 0 1 i a] by simp
          thus False using i False by (simp add: cong_def)
        qed
        have far: "u + b \<le> v" if h: "u < v" "v < k" "(k - u - 1) mod b = (k - v - 1) mod b" for u v
        proof -
          have "k - v - 1 \<le> k - u - 1" using h(1) by linarith
          hence "b dvd (k - u - 1) - (k - v - 1)" using h(3) by (simp only: mod_eq_dvd_iff_nat)
          moreover have "(k - u - 1) - (k - v - 1) = v - u" using h by linarith
          ultimately have "b \<le> v - u" using h(1) by (simp add: dvd_imp_le)
          thus ?thesis using h(1) by linarith
        qed
        show ?thesis
        proof (cases "\<sigma> < \<tau>")
          case True
          have "\<sigma> + b \<le> \<tau>" by (rule far[OF True \<tau>(1)]) (use \<sigma>(3) \<tau>(3) in simp)
          hence t: "a \<le> \<tau>" using ab by linarith
          hence "(Suc i mod a + (\<tau> - a)) mod a = (Suc i mod a + (\<tau> - a) + a) mod a" by (simp only: mod_add_self2)
          also have "Suc i mod a + (\<tau> - a) + a = Suc i mod a + \<tau>" using t by simp
          also have "(Suc i mod a + \<tau>) mod a = 0" by (rule \<tau>(2))
          finally show ?thesis using two[of "\<tau> - a"] t \<tau>(1) ab by simp
        next
          case F: False
          have "\<tau> + b \<le> \<sigma>" by (rule far[OF _ \<sigma>(1)]) (use \<sigma>(3) \<tau>(3) ne F in simp_all)
          hence "\<tau> + a < k" using ab \<sigma>(1) by linarith
          thus ?thesis by (rule two[OF \<tau>(1) _ \<tau>(2)])
        qed
      next
        case R thus ?thesis using xz unfolding s R cycle_p_R[OF si] by blast
      next
        case T thus ?thesis using xz unfolding s T using cycle_p_T by blast
      qed
    qed
  next
    case (Q j)
    have j: "j < b" using x Q by (auto simp: symbols_def)
    have jm: "Suc j mod b < b" using b0 by simp
    have s: "(?E ^^ Suc k) x w \<longleftrightarrow> (?E ^^ k) (Q (Suc j mod b)) w" for w unfolding relpowp_Suc_first Q by simp
    show ?thesis
    proof (cases "Suc j mod b = a")
      case False
      have "(?E ^^ Suc k) x (Q ((Suc j mod b + k) mod b))" unfolding s cycle_q[OF jm] ..
      thus ?thesis using TQ[OF jm False] unfolding common_output_def by blast
    next
      case True
      have "z = Q ((a + k) mod b)" using xz unfolding s True cycle_q[OF ab(2)] .
      have "\<exists>\<sigma><k. (1 mod a + \<sigma>) mod a = 0 \<and> (a + k) mod b = (k - \<sigma> - 1) mod b" using p1 unfolding \<open>z = Q ((a + k) mod b)\<close> cycle_p_Q[OF one] .
      then obtain \<sigma> where \<sigma>: "\<sigma> < k" "(1 mod a + \<sigma>) mod a = 0" "(a + k) mod b = (k - \<sigma> - 1) mod b" by (elim exE conjE)
      have "a dvd Suc \<sigma> + a" by (rule dvd_add[OF dvd_from_mod[OF \<sigma>(2)] dvd_refl])
      moreover have "b dvd Suc \<sigma> + a" by (rule last_cycle_shift[OF \<sigma>(1) \<sigma>(3)[symmetric]])
      ultimately have "a * b dvd Suc \<sigma> + a" using ab(3) by (intro divides_mult)
      hence "a * b \<le> Suc \<sigma> + a" by (intro dvd_imp_le) simp_all
      thus ?thesis using \<sigma>(1) k by (simp add: diff_mult_distrib2)
    qed
  next
    case R thus ?thesis using x by (simp add: symbols_def image_iff)
  next
    case T thus ?thesis using x by simp
  qed
qed

lemma second_construction_differs:
  assumes ab: "a \<ge> 1" "a < b" and k: "a * (b - 1) < k"
  defines "J \<equiv> {j. j < b \<and> j \<noteq> a}"
  shows "common_output (arrow a b J False True) k T (Q (a - 1))" "\<not> common_output (arrow a b J False False) k T (Q (a - 1))"
proof -
  obtain n where n: "k = Suc n" using k by (metis less_imp_Suc_add)
  have one: "1 mod a < a" using ab by simp
  have q: "(arrow a b J False e ^^ Suc n) (Q (a - 1)) w \<longleftrightarrow> w = Q ((a + n) mod b)" for w e
    unfolding relpowp_Suc_first using ab by (simp add: cycle_q[OF ab(2)])
  let ?\<sigma> = "a * (b - 1) - 1"
  have ab1: "a * (b - 1) \<ge> 1" using ab by (simp add: Suc_le_eq)
  have "(1 mod a + ?\<sigma>) mod a = 0"
  proof -
    have "(1 mod a + ?\<sigma>) mod a = (1 + ?\<sigma>) mod a" by (rule mod_add_left_eq)
    also have "1 + ?\<sigma> = a * (b - 1)" using ab1 by (rule le_add_diff_inverse)
    finally show ?thesis by simp
  qed
  moreover have l: "?\<sigma> < n" using k n ab1 by linarith
  moreover have "Suc ?\<sigma> + a = a * b"
  proof -
    obtain c where c: "a * (b - 1) = Suc c" using ab1 by (cases "a * (b - 1)") auto
    have "a * b = a * (b - 1) + a" using ab by (cases b) simp_all
    thus ?thesis unfolding c by simp
  qed
  hence "b dvd Suc ?\<sigma> + a" by simp
  hence "(a + n) mod b = (n - ?\<sigma> - 1) mod b" using last_cycle_shift_converse[OF l, of b a] by simp
  ultimately have "(arrow a b J False False ^^ n) (P (1 mod a)) (Q ((a + n) mod b))" unfolding cycle_p_Q[OF one] by (intro exI conjI)
  hence "(arrow a b J False True ^^ Suc n) T (Q ((a + n) mod b))" unfolding arrow_from_T by blast
  thus "common_output (arrow a b J False True) k T (Q (a - 1))" unfolding n common_output_def using q by blast
  show "\<not> common_output (arrow a b J False False) k T (Q (a - 1))"
  proof
    assume "common_output (arrow a b J False False) k T (Q (a - 1))"
    hence "(arrow a b J False False ^^ Suc n) T (Q ((a + n) mod b))" unfolding n common_output_def q by blast
    then obtain j where "j \<in> J" "(arrow a b J False False ^^ n) (Q j) (Q ((a + n) mod b))"
      unfolding relpowp_Suc_first by auto
    hence j: "j < b" "j \<noteq> a" and "(a + n) mod b = (j + n) mod b" by (auto simp: J_def cycle_q)
    hence "[a + n = j + n] (mod b)" by (simp only: cong_def)
    hence "[a = j] (mod b)" by (simp only: cong_add_rcancel_nat)
    thus False using j ab by (simp add: cong_def)
  qed
qed

end
