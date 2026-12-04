# Rodada 27 · A folha invertida e a ligação de dois ramos

A conjectura de Sumner pede que todo torneio de ordem 2n − 2 contenha toda árvore orientada de ordem n ≥ 2. A rodada obteve dois resultados parciais. **Sete marcas continuam sendo o mínimo após inverter a folha interna no caso inicial. Dois ramos da rodada 26 podem ser ligados pelas pontas, em qualquer direção, em todo torneio com pelo menos 2n − 10 vértices.** [Enunciado geral](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) · [Definições da rodada 26](../26/README.md)

## 1. Inverter a folha interna

O ramo inicial tem onze vértices. Seu caminho é g → u₁ → u₂ → u₃, com p → g ← y, p → c, a → c ← b e c → z. A nova folha recebe a seta u₂ → x. A ponta marcada é u₃. O teorema `one_flip` compara todos os pares ordenados de vértices com o modelo da rodada 23. [Modelo e comparação](Sumner_OutLeaf.lean)

Em um torneio de 16 vértices, numere as posições de 1 a 16. Oriente de posições menores para maiores e inverta apenas a seta entre 1 e 3. Marque as seis primeiras posições. O vértice g recebe de dois vértices distintos, de modo que precisa estar depois do triângulo inicial. As três setas de g até u₃ colocam a ponta na sétima posição ou mais adiante. O mesmo exemplo funciona com uma cauda arbitrariamente longa. [Contraexemplo em Lean](Sumner_OutLeaf.lean)

Sete marcas bastam em todo torneio de ordem pelo menos 16. Se algum b com cinco predecessores e dois sucessores aponta para uma marca, reserve b, essa marca e outro sucessor para u₂, u₃ e x. O lema do caminho da rodada 21 coloca o restante. No outro caso, cada vértice marcado que aponta para outra marca possui pelo menos onze sucessores. Isso permite encaixar o caminho nas marcas e escolher um sucessor livre para x sem comprometer a estrela em c. [Prova do limiar exato](Sumner_OutLeafBounds.lean)

## 3. Recolocar um ramo dentro da cota de Sumner

Considere duas peças enraizadas A e B, de ordens a e b. Suponha que, em todo torneio de ordem pelo menos Nₐ, a raiz de A possa ocupar algum vértice de qualquer conjunto de m marcas. Para B, use Nᵦ e q. O teorema `marked_bridge` liga as duas raízes por uma aresta de direção prescrita quando a ordem do torneio é pelo menos

```text
max(Nₐ + b, Nᵦ + a, a + b + m + q − 2).
```

Além disso, dado qualquer conjunto de m + q − 1 marcas, uma das extremidades da aresta cai nele. No máximo m − 1 vértices deixam de servir como raiz de A, e no máximo q − 1 deixam de servir como raiz de B. Assim, uma das marcas pode desempenhar qualquer um dos dois papéis. Os seus graus de entrada e saída determinam qual peça colocar primeiro. O lema `attach` coloca a segunda no complemento da primeira, preservando todas as setas e a injetividade. [Lema geral e corolário na cota 2n − 2](Sumner_RootBridge.lean)

Para um ramo da rodada 26 de ordem a, basta que o restante B admita uma raiz entre quaisquer b + 4 marcas em torneios de ordem pelo menos K, com K ≤ a + 2b − 2. Nesse caso, a árvore inteira aparece na cota de Sumner. Quando as duas peças são ramos da rodada 26, cada uma economiza quatro marcas em relação à sua ordem. Daí a cota **2n − 10**, para os quatro comprimentos de subdivisão escolhidos independentemente, e **n − 9** marcas para pelo menos uma das pontas. Qualquer ramo sem subdivisões também admite a folha invertida do passo 1. O menor exemplo tem 22 vértices e cabe em todo torneio de ordem pelo menos 34. A otimalidade dessa cota permanece aberta. [Famílias e caso 22 em 34](Sumner_JoinedArms.lean)

**Próxima questão.** Em que condições podemos escolher previamente qual das duas pontas ficará marcada? Essa garantia permitiria reutilizar a árvore já unida como uma peça enraizada na próxima aplicação. A conjectura geral exige ainda tratar árvores que admitam cortes com condições de raiz diferentes das demonstradas aqui.

## Verificação e referências

Lean 4.8.0 e Mathlib v4.8.0 compilaram os cinco módulos. As 25 consultas a `#print axioms` produziram apenas propext, Classical.choice e Quot.sound. O núcleo verificou 1.183 declarações e as suas dependências locais. Uma busca independente testou o contraexemplo de ordem 16 e 400.400 conjuntos de sete marcas, 5.242.880 combinações de torneio, orientações e marcas para duas arestas enraizadas, e 1.500 encaixes de árvores inteiras com pelo menos uma ponta marcada. [Auditoria](Sumner_Audit27.lean) · [Rechecagem pelo núcleo](Sumner_Replay27.lean) · [Verificação independente](check_bridge.cpp) · [Registro da execução](verification.log)

Foram consultados o repositório, a Mathlib, o mural do Left to Solve, os PRs de Formal Conjectures e trabalhos sobre cópias de árvores orientadas em torneios. O obstáculo do triângulo inicial reaproveita as rodadas 19 e 25. A busca não identificou o mesmo critério quantitativo de ligação com marcas. A prioridade bibliográfica permanece indeterminada. Plano no mural #1164161. [Obstrução anterior](../25/Sumner_ForkObstruction.lean) · [Havet e Thomassé](https://perso.ens-lyon.fr/stephan.thomasse/liste/median.pdf) · [Dross e Havet](https://arxiv.org/abs/1812.05167) · [Kühn, Mycroft e Osthus](https://doi.org/10.1112/plms/pdq035) · [Ai e Lian](https://doi.org/10.48550/arXiv.2608.11667)

Para reproduzir com o ambiente da rodada 09 preparado, a partir da raiz do repositório

```sh
cd rodadas/09
lake env bash ../27/recheck.sh
```
