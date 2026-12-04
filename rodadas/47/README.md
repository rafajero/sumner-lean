# Rodada 47 · Estrelas pequenas ligadas a um sumidouro

Sejam pelo menos três estrelas disjuntas. Cada estrela pode ter de zero a três folhas, todas de entrada ou todas de saída, e pelo menos uma tem três folhas. Acrescente um novo sumidouro e uma seta de um vértice marcado de cada estrela ao sumidouro. O centro ou qualquer folha pode ser marcado. Para toda árvore assim obtida, a cota é no máximo $2n-2$. Vale também para a inversão de todas as setas. [Família rotulada em Lean](Sumner_StarFamilies.lean)

O argumento adapta o teorema 3 de Mat, cujo enunciado pede pelo menos quatro folhas na maior estrela. O passo da rodada 46 permite colocar duas estrelas máximas em nove vértices. Para duas estrelas menores ou desiguais, a colocação da maior primeiro dá a cota conjunta de ordem mais um, desde que a menor tenha até duas folhas. Prependendo estrelas de até três folhas, a mesma cota permanece válida para uma floresta de duas ou mais estrelas. [Lema de nove vértices](../46/Sumner_LabelledStars.lean) · [Mat](https://doi.org/10.5281/zenodo.24663659)

Escreva $t=n-1$ e deixe uma estrela de três folhas para o final. Um vértice com $t+1$ predecessores comporta a floresta inteira nessa vizinhança. No caso complementar escolhemos um sumidouro e um centro final com graus adequados. Quando a ligação é por uma folha, reservamos também a imagem da folha marcada. Colocamos a floresta anterior nos predecessores livres do sumidouro e as últimas folhas nos vizinhos livres do centro. A escolha do centro depende do sentido da estrela e do vértice marcado. O lema intermediário aceita um grafo anterior arbitrário de ordem $h$ com cota $h+1$ e uma estrela final de $k$ folhas, para $2\le k\le h+2$. [Seleção dos vértices](Sumner_StarAnchors.lean) · [Colagem preservando marcas e rótulos](Sumner_MarkedStarSink.lean)

Aplicamos o teorema às classes 07 e 08 da rodada 44, conferindo a bijeção dos 13 rótulos e todas as adjacências. Na classe 07, o sumidouro é 1. Os centros são 0, 7 e 8, e as marcas que apontam para 1 são 0, 5 e 6. A classe 08 inverte todas as arestas nos mesmos rótulos. Ambas se imergem em todo torneio de ordem pelo menos 24. A cobertura pelos critérios do projeto chega às 2.266.502 classes do censo da ordem 13. O censo usa Python e C++, e os dois teoremas finais estão em Lean. Mat publicou verificações computacionais até 16. A prioridade bibliográfica da extensão estrutural aqui isolada permanece indeterminada. [Casos nos rótulos originais](Sumner_LastThirteen.lean) · [Censo](../44/README.md)

Na pasta `rodadas/09`, execute `lake env python3 ../34/verify.py ../47`.

O Lean 4.8.0 compilou os arquivos. A auditoria de 11 declarações encontrou apenas os axiomas padrão e o núcleo revalidou 1.627 declarações da cadeia de dependências. [Log](verification.log)

Registro no Left to Solve como [nota pública 1245706](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1245705).
