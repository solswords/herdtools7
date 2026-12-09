func main() => integer
begin
    let word = '0000000000000000000000000000000000000000000000000000000000010000';
    write_memory{64}(word, word);
    return 0;
end;
