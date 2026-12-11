func main() => integer
begin
    let choice = ARBITRARY: integer{7, 20..22};
    let addr = '0000000000000000000000000000000000000000000000000000000000000000';
    if choice == 21 then
        let value = read_memory{8}(addr);
        let take = ARBITRARY: boolean;
        if take then
            return UInt(value);
        end;
    end;
    return choice;
end;
