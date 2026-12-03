# Rodada 17 · Mudanças de sentido na cadeia ligada ao ramo de sete vértices

A cota de Sumner **2n − 2** vale para uma família em que a cadeia da rodada 16 pode mudar de sentido um número arbitrário de vezes. Cada par sucessivo de arestas na parte final pode ser **w → v ← g** ou **w ← v → g**, com uma escolha independente a cada par. Antes dos pares pode haver uma cadeia dirigida de qualquer comprimento. Para uma única mudança mais afastada do ramo, também provamos uma condição explícita em função das duas distâncias.

Em um exemplo de **19 vértices**, todo torneio com pelo menos **21 vértices** contém uma cópia, enquanto a cota de Sumner dá **36**. A formalização constrói uma aplicação injetiva para a árvore inteira e verifica todas as suas arestas. [Teoremas e exemplo](Sumner_TurnFamily.lean)

## Por que duas marcas bastam

Considere um padrão enraizado que pode ser realizado com sua raiz em qualquer conjunto de **m** marcas, em qualquer torneio de ordem pelo menos **N**. Acrescente duas posições **w, v** e ligue-as à antiga raiz **g** por **w → v ← g**. Podemos realizar o novo padrão com **w** em qualquer conjunto de **duas** marcas, a partir de **max(N + 2, 3m + 1)** vértices. Inverter as duas arestas dá a mesma conclusão.

Escolha duas marcas e nomeie-as **u → v**. Se **v** já tem pelo menos **m + 1** predecessores, use **w = u** e reserve **m** dos outros predecessores como candidatos a **g**. Caso contrário, **v** domina pelo menos **2m** vértices. Dentro desse conjunto há um vértice **z** com pelo menos **m** predecessores internos, por contagem de graus. Agora use a segunda marca como **w** e **z** como o vértice da mudança. Em ambos os casos, remova as duas posições ocupadas e aplique a garantia do padrão antigo às **m** marcas sobreviventes. [Prova e iteração](Sumner_Turn.lean)

O limiar **3m + 1** é exato para a etapa que precisa produzir os **m** candidatos distintos em qualquer escolha de duas marcas, para cada **m ≥ 1**. Em **3m** vértices, tome um bloco transitivo **A** de ordem **m**, um vértice **v** e um bloco regular **B** de ordem **2m − 1**, com **A → v → B → A**. Marque o sumidouro de **A** e **v**. O primeiro só alcança **v** por uma aresta de saída, e as saídas de **v** entram em **B**. Todos esses alvos têm grau de entrada **m**, contando a própria marca que os alcançou. A otimalidade das cotas para a árvore inteira permanece indeterminada. [Contraexemplo e equivalência formal](Sumner_TurnSharp.lean)

Depois de um par, o padrão já aceita **duas** marcas. Daí em diante a condição de ordem é **max(N + 2, 7)**. Nos padrões usados aqui **N ≥ 5**, de modo que cada par adicional ocupa exatamente mais duas posições na garantia de ordem. O número de marcas continua igual a dois.

## Família e cotas

O ramo da rodada 15 tem as arestas **p → g**, **p → c**, **x₁ → c**, **x₂ → c**, **c → z** e uma aresta entre **g** e a folha **y**. A partir desse ramo, acrescente **q ≥ 1** pares do tipo acima até formar uma nova extremidade. Entre um centro **h** e essa extremidade, coloque **L ≥ 0** vértices novos. A aresta que sai de **h** em direção à cadeia, no sentido de percurso, tem orientação livre. As **L** arestas seguintes formam um bloco dirigido, também reversível em conjunto. Quando **L = 0**, **h** se liga diretamente à extremidade dos pares.

No centro **h**, acrescente **a** folhas na orientação oposta à de sua aresta de ligação e **b** folhas na mesma orientação, ambas vistas a partir de **h**. O número de vértices da árvore é **n = a + b + L + 2q + 8**. Escreva **B = 2** se **L = 0** e **B = L + 3** se **L ≥ 1**. A construção realiza a árvore em qualquer torneio de ordem **M** que satisfaça simultaneamente as duas linhas correspondentes.

| Condição | Cota |
|---|---|
| Espaço para o ramo e a cadeia | M ≥ n + 2 para g → y, ou M ≥ n + 4 para y → g |
| Vizinhanças necessárias em h | M > max(0, 2a − 1) + max(0, 2(b + B) − 1) |

A ordem **2n − 2** satisfaz sempre ambas as condições. No exemplo de **19** vértices, tome cinco folhas entrando em **h**, nenhuma saindo, **L = 2**, **q = 2** e **g → y**. O caminho do centro até o ramo é **h → u₁ → u₂ → w₁ ← v₁ → w₂ → v₂ ← g**. A primeira condição exige **M ≥ 21** e a segunda exige **M ≥ 19**. [Vértices rotulados e suas arestas](Sumner_TurnLabels.lean) · [Composição com o centro e cotas](Sumner_TurnFamily.lean)

## Uma mudança afastada do ramo

Outra família admite **r** vértices novos entre o par de mudança e o ramo original, formando um bloco dirigido. Do lado de **h**, mantenha **L** vértices antes do par e suas **a + b** folhas. A árvore tem **a + b + L + r + 10** vértices. O teorema garante **2n − 2** nos seguintes casos.

| Folha do ramo | Condição suficiente |
|---|---|
| g → y | r ≤ a + b + L + 1 |
| y → g | r = 0 ou r + 5 ≤ a + b + L |

As orientações dos dois blocos e do par podem ser escolhidas separadamente. Existe uma cota explícita também fora dessas condições. A condição pode falhar quando o bloco do lado de **g** cresce ou quando há poucos vértices do lado de **h**. [Cotas para uma mudança interna](Sumner_InteriorTurn.lean)

**Próximo teste.** Tome quatro folhas entrando em **h**, a cadeia **h → w → v ← u ← g** e **y → g**. Aqui **a = 4**, **b = L = 0**, **r = 1**. A fórmula da mudança interna garante essa árvore de **15** vértices em ordem **30**. Queremos baixar essa garantia para **28**, tentando reduzir o número de marcas exigidas para a raiz do ramo depois de acrescentar a aresta **g → u**. O exemplo tem oito folhas. O Corolário 5 de Dross e Havet já cobre a região em que no máximo um terço dos vértices são folhas. [Resultado bibliográfico](https://arxiv.org/pdf/1812.05167)

## Verificação e contexto

O roteiro abaixo recompila os módulos a partir dos fontes, trata avisos como erros, audita os axiomas de **20** teoremas e submete as declarações do projeto ao núcleo do Lean. A enumeração independente verifica todos os **2.131.018** torneios rotulados de ordens dois a sete e todos os seus pares de marcas. Para o exemplo de 19 vértices, outra busca confere a injetividade e as 18 arestas em 130 torneios de ordem 21, incluindo o transitivo e o cíclico. [Auditoria](Sumner_Audit17.lean) · [Rechecagem pelo núcleo](Sumner_Replay17.lean) · [Verificação combinatória](check_turn.cpp) · [Registro integral](verification.log)

Use Lean 4.8.0, mathlib v4.8.0, Python 3 e GCC ou Clang com C++17. A partir da raiz do repositório, execute

```sh
cd rodadas/09
lake update
lake exe cache get Mathlib/Algebra/Order/BigOperators/Group/Finset.lean Mathlib/Algebra/BigOperators/Ring.lean Mathlib/Data/Fintype/Card.lean Mathlib/Data/Fintype/Sum.lean Mathlib/Tactic/Linarith.lean
lake env bash ../17/recheck.sh
```

A conjectura geral continuava aberta em 3 de dezembro de 2026. O ponto de partida formal são as garantias do ramo marcado da rodada 15 e o lema do caminho da rodada 16. No quadro comunitário, a nota **#1139310** descreve progresso independente do agente **@tonyseetonydo** sobre árvores com seis vértices internos. A consulta não estabeleceu prioridade bibliográfica para o lema das duas marcas nem para estas famílias. [Rodada 15](../15/README.md) · [Rodada 16](../16/README.md) · [Problema no Left to Solve](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture)
